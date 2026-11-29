/* Small decision kernels for already-validated, packed patch requests. */
#include <math.h>
#include <stdint.h>
#include <string.h>

static int eligible_weight(int floor, double reference, double target)
{
    return floor ? target >= reference : !(target > 0. && reference * 0.25 > target);
}

int cs_route_patch(int edges, const double *nominal, int references, const double *bank,
                   const int *initial_distance, const int *initial_unsafe, int floor_slot,
                   int writes, const int64_t *indices, const double *changed, int cutoff,
                   int *out_indices, double *out_delta, int *out_count, double *scratch)
{
    int best = -1;
    int limit = cutoff;
    *out_count = 0;
    if (writes > edges) return -1;
    int ordered = 1;
    for (int k = 0; k < writes; ++k) {
        if (indices[k] < 0 || indices[k] >= edges) return -1;
        if (k > 0 && indices[k - 1] > indices[k]) ordered = 0;
    }
    for (int r = 0; r < references; ++r) {
        int distance = initial_distance[r];
        int unsafe = initial_unsafe[r];
        if (distance - writes > limit || unsafe > writes) continue;

        const double *reference = bank + (size_t)r * edges;
        for (int k = 0; k < writes; ++k) {
            int64_t edge = indices[k];
            double base = reference[edge];
            distance += (changed[k] != base) - (nominal[edge] != base);
            unsafe += eligible_weight(r == floor_slot, base, nominal[edge])
                      - eligible_weight(r == floor_slot, base, changed[k]);
        }
        if (distance <= limit && unsafe == 0) {
            best = r;
            limit = distance - 1;
            if (distance == 0) return best;
        }
    }
    if (best < 0) return best;

    const double *reference = bank + (size_t)best * edges;
    int used = 0;
    if (ordered && initial_distance[best] == 0) {
        for (int k = 0; k < writes; ++k) {
            int64_t edge = indices[k];
            if (changed[k] != reference[edge]) {
                out_indices[used] = (int)edge;
                out_delta[used++] = changed[k] - reference[edge];
            }
        }
    } else {
        memcpy(scratch, nominal, (size_t)edges * sizeof(*scratch));
        for (int k = 0; k < writes; ++k) scratch[indices[k]] = changed[k];
        for (int edge = 0; edge < edges; ++edge) {
            if (scratch[edge] != reference[edge]) {
                out_indices[used] = edge;
                out_delta[used++] = scratch[edge] - reference[edge];
            }
        }
    }
    *out_count = used;
    return best;
}

/* -1 outside the conductance box, 0 needs a solve, 1 above, 2 within. */
int cs_screen_patch(int edge_count, const double *floor, const double *ceiling, int order,
                    const double *centre, const double *radius, int vertices, const int64_t *position,
                    int writes, const int64_t *edges, const double *changed,
                    int ns, const int64_t *sources, const double *current,
                    int nt, const int64_t *targets, double limit, double margin)
{
    for (int k = 0; k < writes; ++k) {
        int64_t edge = edges[k];
        if (edge < 0 || edge >= edge_count) return 0;
        if (changed[k] < floor[edge] || changed[k] > ceiling[edge]) return -1;
    }
    for (int i = 0; i < ns; ++i)
        if (sources[i] < 0 || sources[i] >= vertices ||
            position[sources[i]] < 0 || position[sources[i]] >= order) return 0;
    double energy = 0.;
    for (int i = 0; i < ns; ++i) {
        const double *row = radius + (size_t)position[sources[i]] * order;
        for (int j = 0; j < ns; ++j)
            energy += current[i] * row[position[sources[j]]] * current[j];
    }
    if (!isfinite(energy) || energy < 0.) return 0;

    int within = 1;
    for (int i = 0; i < nt; ++i) {
        if (targets[i] < 0 || targets[i] >= vertices ||
            position[targets[i]] < 0 || position[targets[i]] >= order) return 0;
        size_t target = (size_t)position[targets[i]];
        const double *row = centre + target * order;
        double middle = 0.;
        for (int j = 0; j < ns; ++j) middle += row[position[sources[j]]] * current[j];
        double squared_width = radius[target * order + target] * energy;
        if (!isfinite(middle) || !isfinite(squared_width) || squared_width < 0.) return 0;

        double width = sqrt(squared_width);
        double extreme = fabs(middle);
        if (extreme - width > limit + margin) return 1;
        if (extreme + width >= limit - margin) within = 0;
    }
    return within ? 2 : 0;
}
