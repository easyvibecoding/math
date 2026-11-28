#include <cholmod.h>
#include <dmumps_c.h>
#include <stdlib.h>

_Static_assert(sizeof(MUMPS_INT) == sizeof(int), "the MUMPS bridge requires 32-bit indices");

typedef struct {
    cholmod_common common;
    cholmod_factor *factor;
    cholmod_dense *x, *y, *e;
    cholmod_sparse *xset;
    double *rhs;
    int *pattern;
    unsigned char *marked;
    int n;
    int selected;
} CholmodFactor;

void ps_cholmod_free(CholmodFactor *state)
{
    if (!state) return;
    cholmod_free_factor(&state->factor, &state->common);
    cholmod_free_dense(&state->x, &state->common);
    cholmod_free_dense(&state->y, &state->common);
    cholmod_free_dense(&state->e, &state->common);
    cholmod_free_sparse(&state->xset, &state->common);
    cholmod_finish(&state->common);
    free(state->rhs);
    free(state->pattern);
    free(state->marked);
    free(state);
}

CholmodFactor *ps_cholmod_factor(int n, int *p, int *i, double *x, int selected)
{
    CholmodFactor *state = calloc(1, sizeof(*state));
    if (!state) return NULL;
    cholmod_start(&state->common);
    state->common.print = 0;
    state->common.nthreads_max = 1;
    state->common.supernodal = selected ? CHOLMOD_SIMPLICIAL : CHOLMOD_AUTO;
    state->n = n;
    state->selected = selected;

    cholmod_sparse a = {
        .nrow = n, .ncol = n, .nzmax = p[n], .p = p, .i = i, .x = x,
        .stype = -1, .itype = CHOLMOD_INT, .xtype = CHOLMOD_REAL,
        .dtype = CHOLMOD_DOUBLE, .sorted = 1, .packed = 1,
    };
    state->factor = cholmod_analyze(&a, &state->common);
    if (!state->factor || !cholmod_factorize(&a, state->factor, &state->common)
        || state->factor->minor != (size_t)n) {
        ps_cholmod_free(state);
        return NULL;
    }

    state->rhs = calloc(n, sizeof(*state->rhs));
    if (selected) {
        state->pattern = malloc((size_t)n * sizeof(*state->pattern));
        state->marked = calloc(n, sizeof(*state->marked));
    }
    if (!state->rhs || (selected && (!state->pattern || !state->marked))) {
        ps_cholmod_free(state);
        return NULL;
    }
    return state;
}

static int add_pattern(CholmodFactor *state, const int *indices, int count, int used)
{
    for (int i = 0; i < count; ++i) {
        int v = indices[i];
        if (!state->marked[v]) {
            state->pattern[used++] = v;
            state->marked[v] = 1;
        }
    }
    return used;
}

int ps_cholmod_solve(CholmodFactor *state, int ns, const int *source, const double *values,
                    int nt, const int *target, double *answer)
{
    for (int i = 0; i < ns; ++i) state->rhs[source[i]] += values[i];
    int pattern_size = 0;
    if (state->selected) {
        pattern_size = add_pattern(state, source, ns, 0);
        /* Mark output rows as structural zeros so they belong to the solve pattern. */
        pattern_size = add_pattern(state, target, nt, pattern_size);
    }
    int p[] = {0, pattern_size};
    cholmod_sparse bset = {
        .nrow = state->n, .ncol = 1, .nzmax = pattern_size, .p = p, .i = state->pattern,
        .itype = CHOLMOD_INT, .xtype = CHOLMOD_PATTERN, .dtype = CHOLMOD_DOUBLE, .packed = 1,
    };
    cholmod_dense b = {
        .nrow = state->n, .ncol = 1, .nzmax = state->n, .d = state->n,
        .x = state->rhs, .xtype = CHOLMOD_REAL, .dtype = CHOLMOD_DOUBLE,
    };
    int ok = cholmod_solve2(CHOLMOD_A, state->factor, &b, state->selected ? &bset : NULL,
                           &state->x, &state->xset, &state->y, &state->e, &state->common);
    for (int i = 0; i < ns; ++i) state->rhs[source[i]] = 0.;
    for (int i = 0; i < pattern_size; ++i) state->marked[state->pattern[i]] = 0;
    if (!ok) return 0;
    const double *x = state->x->x;
    for (int i = 0; i < nt; ++i) answer[i] = x[target[i]];
    return 1;
}

typedef struct {
    DMUMPS_STRUC_C solver;
    double *rhs;
    int rhs_ptr[2];
} MumpsFactor;

void ps_mumps_free(MumpsFactor *state)
{
    if (!state) return;
    state->solver.job = -2;
    dmumps_c(&state->solver);
    free(state->rhs);
    free(state);
}

MumpsFactor *ps_mumps_factor(int n, int entries, int *i, int *j, double *x, int *status)
{
    MumpsFactor *state = calloc(1, sizeof(*state));
    if (!state) {
        *status = -1;
        return NULL;
    }
    DMUMPS_STRUC_C *mumps = &state->solver;
    mumps->par = 1;
    mumps->sym = 1;
    mumps->comm_fortran = -987654;
    mumps->job = -1;
    dmumps_c(mumps);
    mumps->icntl[0] = mumps->icntl[1] = mumps->icntl[2] = -1;
    mumps->icntl[3] = 0;
    mumps->icntl[9] = mumps->icntl[10] = 0;
    mumps->icntl[15] = 1;
    mumps->icntl[19] = 1;
    mumps->n = n;
    mumps->nnz = entries;
    mumps->irn = i;
    mumps->jcn = j;
    mumps->a = x;
    mumps->job = 4;
    dmumps_c(mumps);
    *status = mumps->infog[0];
    if (*status < 0) {
        ps_mumps_free(state);
        return NULL;
    }
    state->rhs = malloc((size_t)n * sizeof(*state->rhs));
    if (!state->rhs) {
        *status = -1;
        ps_mumps_free(state);
        return NULL;
    }
    return state;
}

int ps_mumps_solve(MumpsFactor *state, int ns, int *source, double *values,
                  int nt, const int *target, double *answer)
{
    DMUMPS_STRUC_C *mumps = &state->solver;
    state->rhs_ptr[0] = 1;
    state->rhs_ptr[1] = ns + 1;
    mumps->icntl[29] = 0;
    mumps->nrhs = 1;
    mumps->lrhs = mumps->n;
    mumps->rhs = state->rhs;
    mumps->nz_rhs = ns;
    mumps->irhs_ptr = state->rhs_ptr;
    mumps->irhs_sparse = source;
    mumps->rhs_sparse = values;
    mumps->job = 3;
    dmumps_c(mumps);
    if (mumps->infog[0] >= 0) {
        for (int i = 0; i < nt; ++i) answer[i] = state->rhs[target[i]];
    }
    return mumps->infog[0];
}

int ps_mumps_inverse(MumpsFactor *state, int entries, int *p, int *i, double *x)
{
    DMUMPS_STRUC_C *mumps = &state->solver;
    mumps->icntl[29] = 1;
    mumps->nrhs = mumps->n;
    mumps->rhs = NULL;
    mumps->nz_rhs = entries;
    mumps->irhs_ptr = p;
    mumps->irhs_sparse = i;
    mumps->rhs_sparse = x;
    mumps->job = 3;
    dmumps_c(mumps);
    return mumps->infog[0];
}

void ps_cholmod_version(int *version)
{
    cholmod_version(version);
}

const char *ps_mumps_version(void)
{
    return MUMPS_VERSION;
}
