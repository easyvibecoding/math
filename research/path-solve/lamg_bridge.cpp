#include <networkit/algebraic/CSRMatrix.hpp>
#include <networkit/auxiliary/Random.hpp>
#include <networkit/numerics/LAMG/Lamg.hpp>

#include <memory>
#include <omp.h>
#include <vector>

using NetworKit::CSRMatrix;
using NetworKit::Vector;

struct LamgFactor {
    explicit LamgFactor(int size, double tolerance)
        : n(size), solver(tolerance), rhs(size + 1), result(size + 1) {}
    int n;
    NetworKit::Lamg<CSRMatrix> solver;
    Vector rhs, result;
};

extern "C" LamgFactor *ps_lamg_factor(int n, const int *p, const int *i, const double *x,
                                      double ground, double tolerance)
{
    try {
        auto state = std::make_unique<LamgFactor>(n, tolerance);
        omp_set_num_threads(1);
        Aux::Random::setSeed(5719, false);
        // Complete the grounded matrix to a connected Laplacian with one ground vertex.
        std::vector<NetworKit::index> rows, columns;
        std::vector<double> values;
        rows.reserve(n + 2);
        columns.reserve(static_cast<size_t>(p[n]) + 2 * n + 1);
        values.reserve(columns.capacity());
        for (int row = 0; row < n; ++row) {
            rows.push_back(columns.size());
            columns.insert(columns.end(), i + p[row], i + p[row + 1]);
            values.insert(values.end(), x + p[row], x + p[row + 1]);
            columns.push_back(n);
            values.push_back(-ground);
        }
        rows.push_back(columns.size());
        for (int row = 0; row < n; ++row) {
            columns.push_back(row);
            values.push_back(-ground);
        }
        columns.push_back(n);
        values.push_back(ground * n);
        rows.push_back(columns.size());
        state->solver.setupConnected(CSRMatrix(n + 1, n + 1, rows, columns, values, 0., true));
        return state.release();
    } catch (...) {
        return nullptr;
    }
}

extern "C" int ps_lamg_solve(LamgFactor *state, int ns, const int *source, const double *values,
                            int nt, const int *target, double *answer, double *relative_residual)
{
    try {
        double ground_input = 0.;
        for (int j = 0; j < ns; ++j) {
            state->rhs[source[j]] += values[j];
            ground_input -= values[j];
        }
        state->rhs[state->n] = ground_input;
        for (int i = 0; i <= state->n; ++i) state->result[i] = 0.;
        double rhs_norm = state->rhs.length();
        auto status = state->solver.solve(state->rhs, state->result, 3000, 150);
        *relative_residual = rhs_norm ? status.residual / rhs_norm : 0.;
        for (int j = 0; j < ns; ++j) state->rhs[source[j]] = 0.;
        for (int j = 0; j < nt; ++j) answer[j] = state->result[target[j]] - state->result[state->n];
        return status.converged ? static_cast<int>(status.numIters) : -1;
    } catch (...) {
        return -1;
    }
}

extern "C" void ps_lamg_free(LamgFactor *state)
{
    delete state;
}
