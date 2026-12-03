// Independent interval integration for the 93/200 frame-energy certificate.
// The high-pair domain is integrated in (height, conditional split) coordinates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using Wide = __uint128_t;
using Int = std::uint64_t;
constexpr Int p = 93, q = 200, delta = q - 2*p;
constexpr Int root_scale = 10000000, area_scale = 10000000000000;
constexpr Int pi_num = 314160, pi_den = 100000;
constexpr int N = 384, B = 96;

struct Interval { Int lo, hi; };

Interval root(Wide num, Wide den) {
    if (!den || num > den) throw std::invalid_argument("root outside the unit interval");
    const Wide target = num * root_scale * root_scale;
    Int lo = 0, hi = root_scale + 1;
    while (hi - lo > 1) {
        const Int mid = lo + (hi - lo) / 2;
        if (Wide(mid) * mid * den <= target) lo = mid;
        else hi = mid;
    }
    return {lo, lo + (Wide(lo) * lo * den != target)};
}

Wide sq(Int x) { return Wide(x) * x; }
Int positive(Int x, Int y) { return x > y ? x-y : 0; }

bool below(Int numerator, int bin) {
    return q*sq(numerator) <= Wide(p)*root_scale*root_scale*(B*B+bin*bin);
}

bool miss(Interval p_, Interval h, int bin) {
    const int l = bin, r = bin + 1;
    const Int x = p_.hi, y = h.hi;
    bool first;
    if (B*y <= l*x) first = below(B*x+l*y, l);
    else if (B*y >= r*x) first = below(B*x+r*y, r);
    else first = q*(sq(x)+sq(y)) <= Wide(p)*root_scale*root_scale;
    return first && below(positive(B*h.hi, l*p_.lo), l) &&
                    below(positive(r*p_.hi, B*h.lo), r);
}

bool larger(Int numerator, Int target, int bin) {
    return sq(numerator) > sq(target)*(B*B+bin*bin);
}

bool suppress(Interval a, Interval b, Int target, int bin) {
    const int l = bin, r = bin + 1;
    if (larger(B*a.lo+l*b.lo, target, l) &&
        larger(B*a.lo+r*b.lo, target, r)) return true;
    return larger(positive(B*b.lo, r*a.hi), target, r) ||
           larger(positive(l*a.lo, B*b.hi), target, r);
}

using Counts = std::array<int, B>;
using Grid = std::array<std::array<Int, B>, B>;

Counts miss_counts(Interval x, Interval h) {
    Counts out{};
    for (int t=0; t<B; ++t) out[t] = miss(x,h,t) + miss(h,x,t);
    return out;
}

Counts suppress_counts(Interval x, Interval h, Int target) {
    Counts out{};
    for (int t=0; t<B; ++t) out[t] = suppress(x,h,target,t) + suppress(h,x,target,t);
    return out;
}

int main() {
    Grid overlap{}, suppression{};
    // Per sign, the density in the squared coordinates is 1/(8 pi sqrt(x y (1-x-y))).
    const Wide d = q*N;
    std::array<Interval, N+1> coords{};
    std::array<Interval, 2*N+1> heights{};
    for (int i=0; i<=N; ++i) coords[i] = root(p*i, d);
    for (int i=0; i<=2*N; ++i) heights[i] = root(d-p*i, d);
    for (int i=0; i<N; ++i) for (int j=i; j<N; ++j) {
        Interval h{heights[i+j+2].lo, heights[i+j].hi};
        auto a = miss_counts({coords[i].lo,coords[i+1].hi}, h);
        if (std::none_of(a.begin(),a.end(),[](int v){return v!=0;})) continue;
        auto b = miss_counts({coords[j].lo,coords[j+1].hi}, h);
        auto rr = root(Wide(p)*p*(i+1)*(j+1)*(d-p*(i+j)), d*d*d).hi;
        Int weight = Wide(area_scale)*p*p*pi_den*root_scale/(d*d*8*pi_num*rr);
        for (int k=0; k<B; ++k) if (a[k])
            for (int l=0; l<B; ++l) if (b[l]) {
                auto w = weight*a[k]*b[l];
                overlap[k][l] += w;
                if (i != j) overlap[l][k] += w;
            }
    }
    // v=|z3|/sqrt(delta/q), with x and y dividing the residual proportion in [0,1].
    // The density per sign in (|z3|,x) is 1/(4 pi sqrt(x y)).
    const Int rdelta = root(delta,q).lo;
    const Wide n2 = Wide(N)*N, n4 = n2*n2, den = q*n2*N;
    for (int i=0; i<N; ++i) {
        const Wide lo = n2-Wide(i+1)*(i+1), hi = n2-Wide(i)*i;
        if (!lo) continue;
        Interval h{root(Wide(delta)*i*i,q*n2).lo,root(Wide(delta)*(i+1)*(i+1),q*n2).hi};
        for (int j=0; j<(N+1)/2; ++j) {
            Interval x{root(p*n2*N + delta*lo*j,den).lo,
                       root(p*n2*N + delta*hi*(j+1),den).hi};
            Interval y{root(p*n2*N + delta*lo*(N-j-1),den).lo,
                       root(p*n2*N + delta*hi*(N-j),den).hi};
            const Counts a = suppress_counts(y,h,x.hi), b = suppress_counts(x,h,y.hi);
            const Int weight = Wide(area_scale)*rdelta*delta*lo*pi_den*root_scale /
                               (q*n4*4*pi_num*x.hi*y.hi);
            for (int k=0; k<B; ++k) for (int l=0; l<B; ++l) {
                const auto w = weight*(4-(2-a[k])*(2-b[l]));
                suppression[k][l] += w;
                if (j != N-j-1) suppression[l][k] += w;
            }
        }
    }
    std::cout << B << ' ' << N << ' ' << area_scale << '\n';
    for (int i=0; i<B; ++i) for (int j=0; j<B; ++j)
        std::cout << i << ' ' << j << ' ' << overlap[i][j] << ' ' << suppression[i][j] << '\n';
}
