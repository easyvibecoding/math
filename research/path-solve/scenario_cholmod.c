/* Prepared native sparse update, with an independent factor for each scenario. */
#include <cholmod.h>
#include <math.h>
#include <stdlib.h>

typedef struct {
    cholmod_common common;
    cholmod_factor *baseline;
    cholmod_dense *rhs, *x, *y, *e;
    cholmod_sparse *xset;
    int *inverse_order, *pattern;
    unsigned char *marked;
    int n;
} ScenarioFactor;

void cs_release(ScenarioFactor *state)
{
    if (!state) return;
    cholmod_free_factor(&state->baseline, &state->common);
    cholmod_free_dense(&state->rhs, &state->common);
    cholmod_free_dense(&state->x, &state->common);
    cholmod_free_dense(&state->y, &state->common);
    cholmod_free_dense(&state->e, &state->common);
    cholmod_free_sparse(&state->xset, &state->common);
    cholmod_finish(&state->common);
    free(state->inverse_order);
    free(state->pattern);
    free(state->marked);
    free(state);
}

ScenarioFactor *cs_prepare(int n, int *p, int *i, double *x)
{
    ScenarioFactor *state = calloc(1, sizeof(*state));
    if (!state) return NULL;
    cholmod_start(&state->common);
    state->common.print = 0;
    state->common.nthreads_max = 1;
    state->common.supernodal = CHOLMOD_SIMPLICIAL;
    state->common.final_ll = 0;
    state->common.final_pack = 0;
    state->n = n;
    cholmod_sparse matrix = {
        .nrow = n, .ncol = n, .nzmax = p[n], .p = p, .i = i, .x = x,
        .stype = -1, .itype = CHOLMOD_INT, .xtype = CHOLMOD_REAL,
        .dtype = CHOLMOD_DOUBLE, .sorted = 1, .packed = 1,
    };
    state->baseline = cholmod_analyze(&matrix, &state->common);
    state->rhs = cholmod_zeros(n, 1, CHOLMOD_REAL, &state->common);
    state->inverse_order = malloc((size_t)n * sizeof(*state->inverse_order));
    state->pattern = malloc((size_t)n * sizeof(*state->pattern));
    state->marked = calloc((size_t)n, sizeof(*state->marked));
    if (!state->baseline || !state->rhs || !state->inverse_order || !state->pattern || !state->marked
        || !cholmod_factorize(&matrix, state->baseline, &state->common)
        || state->baseline->minor != (size_t)n) {
        cs_release(state);
        return NULL;
    }
    const int *permutation = state->baseline->Perm;
    for (int v = 0; v < n; ++v) state->inverse_order[permutation[v]] = v;
    return state;
}

static int modify(ScenarioFactor *state, cholmod_factor *factor, int positive,
                  int count, const int *u, const int *v, const double *delta)
{
    int rank = 0;
    for (int k = 0; k < count; ++k)
        rank += positive ? delta[k] > 0 : delta[k] < 0;
    if (!rank) return 1;
    cholmod_sparse *change = cholmod_allocate_sparse(
        state->n, rank, (size_t)2 * rank, 1, 1, 0, CHOLMOD_REAL, &state->common);
    if (!change) return 0;
    int *offset = change->p;
    int *indices = change->i;
    double *values = change->x;
    int used = 0;
    for (int k = 0; k < count; ++k) {
        if (positive ? delta[k] <= 0 : delta[k] >= 0) continue;
        int a = state->inverse_order[u[k]];
        int b = state->inverse_order[v[k]];
        double root = sqrt(fabs(delta[k]));
        offset[used / 2] = used;
        indices[used] = a < b ? a : b;
        indices[used + 1] = a < b ? b : a;
        values[used] = root;
        values[used + 1] = -root;
        used += 2;
    }
    offset[rank] = used;
    int ok = cholmod_updown(positive, change, factor, &state->common);
    cholmod_free_sparse(&change, &state->common);
    return ok;
}

static int add_pattern(ScenarioFactor *state, int count, const int *indices, int used)
{
    for (int i = 0; i < count; ++i) {
        int vertex = indices[i];
        if (!state->marked[vertex]) {
            state->pattern[used++] = vertex;
            state->marked[vertex] = 1;
        }
    }
    return used;
}

int cs_solve(ScenarioFactor *state, int count, const int *u, const int *v, const double *delta,
             int ns, const int *sources, const double *values, int nt, const int *targets,
             double *result)
{
    cholmod_factor *factor = cholmod_copy_factor(state->baseline, &state->common);
    if (!factor) return 0;
    int ok = modify(state, factor, 1, count, u, v, delta)
          && modify(state, factor, 0, count, u, v, delta);
    if (ok) {
        double *rhs = state->rhs->x;
        for (int k = 0; k < ns; ++k) rhs[sources[k]] += values[k];
        int pattern_size = add_pattern(state, ns, sources, 0);
        pattern_size = add_pattern(state, nt, targets, pattern_size);
        int offsets[] = {0, pattern_size};
        cholmod_sparse bset = {
            .nrow = state->n, .ncol = 1, .nzmax = pattern_size, .p = offsets, .i = state->pattern,
            .itype = CHOLMOD_INT, .xtype = CHOLMOD_PATTERN, .dtype = CHOLMOD_DOUBLE, .packed = 1,
        };
        ok = cholmod_solve2(CHOLMOD_A, factor, state->rhs, &bset,
                           &state->x, &state->xset, &state->y, &state->e, &state->common);
        for (int k = 0; k < ns; ++k) rhs[sources[k]] = 0.;
        for (int k = 0; k < pattern_size; ++k) state->marked[state->pattern[k]] = 0;
        if (ok) {
            const double *x = state->x->x;
            for (int k = 0; k < nt; ++k) result[k] = x[targets[k]];
        }
    }
    cholmod_free_factor(&factor, &state->common);
    return ok;
}

int cs_version(int *version)
{
    return cholmod_version(version);
}

/* A unit right-hand side in a simplicial LDL' factor touches one ancestor path.
   Return the sparse column D^(-1/2)L^(-1)P e_vertex in factor order. */
int cs_forward_unit(ScenarioFactor *state, int vertex, int *rows, double *values)
{
    const cholmod_factor *factor = state->baseline;
    if (vertex < 0 || vertex >= state->n || factor->is_super || factor->is_ll) return -1;
    const int *offset = factor->p, *index = factor->i, *length = factor->nz;
    const double *lower = factor->x;
    double *work = state->rhs->x;
    int column = state->inverse_order[vertex], count = 0;
    work[column] = 1.0;
    for (;;) {
        int first = offset[column];
        double value = work[column];
        work[column] = 0.0;
        rows[count] = column;
        values[count++] = value / sqrt(lower[first]);
        for (int k = first + 1; k < first + length[column]; ++k) {
            work[index[k]] -= lower[k] * value;
        }
        if (length[column] == 1) break;
        column = index[first + 1];
    }
    return count;
}

int cs_solve_prepared(ScenarioFactor *state, int ns, const int *sources, const double *values,
                      int nt, const int *targets, double *result)
{
    double *rhs = state->rhs->x;
    for (int k = 0; k < ns; ++k) rhs[sources[k]] += values[k];
    cholmod_dense *solution = cholmod_solve(CHOLMOD_A, state->baseline, state->rhs, &state->common);
    for (int k = 0; k < ns; ++k) rhs[sources[k]] = 0.;
    if (!solution) return 0;
    const double *x = solution->x;
    for (int k = 0; k < nt; ++k) result[k] = x[targets[k]];
    cholmod_free_dense(&solution, &state->common);
    return 1;
}

/* Reuse the symbolic pattern and replace every numeric entry of the factor. */
int cs_refactor_prepared(ScenarioFactor *state, int *p, int *i, double *x)
{
    int n = state->n;
    cholmod_sparse matrix = {
        .nrow = n, .ncol = n, .nzmax = p[n], .p = p, .i = i, .x = x,
        .stype = -1, .itype = CHOLMOD_INT, .xtype = CHOLMOD_REAL,
        .dtype = CHOLMOD_DOUBLE, .sorted = 1, .packed = 1,
    };
    return cholmod_factorize(&matrix, state->baseline, &state->common)
        && state->baseline->minor == (size_t)n;
}
