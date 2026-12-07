// Exact bit-set replay for four distinct ports, with optional residual witnesses.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace {
constexpr int maxSupports = 13;
using FourPorts = std::array<int, 4>;
using SupportOrder = std::array<int, maxSupports>;
using OrderSet = std::uint32_t;

struct PortSweeps {
    std::map<FourPorts, int> orderIndex;
    std::set<OrderSet> visitedSets;

    PortSweeps() {
        FourPorts order{0, 1, 2, 3};
        int index = 0;
        do {
            orderIndex.emplace(order, index++);
        } while (std::next_permutation(order.begin(), order.end()));
        for (const auto& entry : orderIndex) {
            visit(entry.first, entry.first, 0);
        }
    }

    OrderSet bit(const FourPorts& order) const {
        return OrderSet{1} << orderIndex.at(order);
    }

    void visit(const FourPorts& initial, FourPorts order, OrderSet visited) {
        visited |= bit(order);
        if (std::equal(initial.begin(), initial.end(), order.rbegin())) {
            visitedSets.insert(visited);
            return;
        }
        FourPorts ranks{};
        for (int i = 0; i < 4; ++i) {
            ranks[initial[i]] = i;
        }
        for (int i = 0; i < 3; ++i) {
            if (ranks[order[i]] < ranks[order[i + 1]]) {
                std::swap(order[i], order[i + 1]);
                visit(initial, order, visited);
                std::swap(order[i], order[i + 1]);
            }
        }
    }

    bool covers(OrderSet admissible) const {
        return std::all_of(visitedSets.begin(), visitedSets.end(),
                           [=](OrderSet visited) { return (admissible & visited) != 0; });
    }
};

bool secondOrderExists(const SupportOrder& ranks, const SupportOrder& blue, int n) {
    std::array<int, maxSupports> predecessors{};
    for (int a = 0; a + 1 < n; ++a) {
        int b = a + 1;
        if (ranks[a] < ranks[b]) {
            predecessors[b] |= 1 << a;
        } else {
            predecessors[a] |= 1 << b;
        }
    }
    for (int i = 1; i < n; ++i) {
        int a = blue[i - 1];
        int b = blue[i];
        if (ranks[a] < ranks[b]) {
            predecessors[a] |= 1 << b;
        } else {
            predecessors[b] |= 1 << a;
        }
    }
    int processed = 0;
    for (;;) {
        int before = processed;
        for (int i = 0; i < n; ++i) {
            if ((predecessors[i] & ~processed) == 0) {
                processed |= 1 << i;
            }
        }
        if (before == processed) {
            return processed == (1 << n) - 1;
        }
    }
}

int crossedGroups(const SupportOrder& ranks, int a, int b, int c, int d) {
    auto separates = [&](int p, int q, int r, int s) {
        return std::max(ranks[p],ranks[q]) < std::min(ranks[r],ranks[s])
            || std::max(ranks[r],ranks[s]) < std::min(ranks[p],ranks[q]);
    };
    int first = separates(a,c,b,d) ? 1 : 0;
    int second = separates(a,d,b,c) ? 2 : 0;
    return first | second;
}

bool profileCovered(const PortSweeps& sweeps, const std::vector<SupportOrder>& ranks,
                    const SupportOrder& blue, const FourPorts& ports, int n, bool crossed) {
    OrderSet admissible = 0;
    int groups=0;
    for (const auto& first : ranks) {
        FourPorts projection{0, 1, 2, 3};
        std::sort(projection.begin(), projection.end(),
                  [&](int a, int b) { return first[ports[a]] < first[ports[b]]; });
        OrderSet bit = sweeps.bit(projection);
        if (!(admissible & bit) && secondOrderExists(first, blue, n)) {
            admissible |= bit;
            if (crossed) {
                groups |= crossedGroups(first,0,n-1,blue[0],blue[n-1]);
            }
            if (crossed ? groups==3 : sweeps.covers(admissible)) {
                return true;
            }
        }
    }
    return false;
}

bool checkSize(const PortSweeps& sweeps, int n, int expectedDistinct, int expectedShared, bool crossed=false) {
    SupportOrder row{};
    std::iota(row.begin(), row.end(), 0);
    std::vector<SupportOrder> ranks;
    do {
        SupportOrder first{};
        for (int i = 0; i < n; ++i) {
            first[row[i]] = i;
        }
        ranks.push_back(first);
    } while (std::next_permutation(row.begin(), row.begin() + n));

    int distinct = 0;
    int shared = 0;
    do {
        if (row[0] > row[n - 1]) {
            continue;
        }
        bool overlap = false;
        for (int i = 1; i < n; ++i) {
            if (std::abs(row[i] - row[i - 1]) == 1) {
                overlap = true;
                break;
            }
        }
        if (overlap) {
            continue;
        }
        FourPorts ports{0, n - 1, row[0], row[n - 1]};
        std::sort(ports.begin(), ports.end());
        if (std::adjacent_find(ports.begin(), ports.end()) != ports.end()) {
            ++shared;
            continue;
        }
        ++distinct;
        if (!profileCovered(sweeps, ranks, row, ports, n, crossed)) {
            std::cerr << (crossed ? "Crossed pairing missed for blue path " : "Projection sweep missed for blue path ");
            for (int i = 0; i < n; ++i) {
                std::cerr << static_cast<char>('A' + row[i]);
            }
            std::cerr << '\n';
            return false;
        }
    } while (std::next_permutation(row.begin(), row.begin() + n));
    std::cout << n << ' ' << distinct << ' ' << shared << '\n';
    return distinct == expectedDistinct && shared == expectedShared;
}

struct CycleNeighbors {
    std::array<std::array<int, 2>, maxSupports> neighbors{};
    std::array<OrderSet, maxSupports> masks{};

    CycleNeighbors(const SupportOrder& cycle, int n) {
        for (int i = 0; i < n; ++i) {
            int v = cycle[i];
            int a = cycle[(i+n-1)%n];
            int b = cycle[(i+1)%n];
            neighbors[v] = {a, b};
            masks[v] = (OrderSet{1} << a) | (OrderSet{1} << b);
        }
    }

    bool has(int a, int b) const { return (masks[a] & (OrderSet{1} << b)) != 0; }

    bool shortcutBlocked(int v, const CycleNeighbors& other) const {
        return other.has(neighbors[v][0], neighbors[v][1]);
    }

    int beyond(int at, int toward) const {
        return neighbors[at][0] == toward ? neighbors[at][1] : neighbors[at][0];
    }
};

bool largerShortcut(const SupportOrder& cycle, const CycleNeighbors& own,
                    const CycleNeighbors& other, OrderSet protectedNodes, int n) {
    auto isProtected = [&](int v) { return (protectedNodes & (OrderSet{1} << v)) != 0; };
    for (int i = 0; i < n; ++i) {
        int a=cycle[i], b=cycle[(i+1)%n], c=cycle[(i+2)%n];
        int d=cycle[(i+3)%n], e=cycle[(i+4)%n], f=cycle[(i+5)%n];
        // The doubled shortcut uses red bcde and the blue paths through c and d.
        if (!isProtected(c) && !isProtected(d) && other.has(c,e) && other.has(d,b) && !other.has(b,e)) {
            int left=other.beyond(c,e), right=other.beyond(d,b);
            if (!own.has(left,e) && !own.has(b,right)) {
                return true;
            }
        }
        // For the packet, the same red window is named puabjq.
        if (isProtected(b) || isProtected(c) || isProtected(d) || isProtected(e)
            || !other.has(b,d) || !other.has(b,e) || !other.has(e,c) || !other.has(e,b)) {
            continue;
        }
        int r=other.beyond(d,b), s=other.beyond(c,e);
        bool sameShortcut=(a==r && f==s) || (a==s && f==r);
        if (!sameShortcut && !other.has(a,f) && !own.has(r,s)) {
            return true;
        }
    }
    return false;
}

template <typename Accept>
bool scanResiduals(int n, Accept accept) {
    SupportOrder red{}, blue{};
    std::iota(red.begin(), red.end(), 0);
    blue=red;
    CycleNeighbors rn(red,n);
    int profiles=0, residuals=0;
    do {
        if (blue[1] > blue[n-1]) {
            continue;
        }
        bool disjoint=true;
        for (int i=0; i<n; ++i) {
            if (rn.has(blue[i],blue[(i+1)%n])) {
                disjoint=false;
                break;
            }
        }
        if (!disjoint) {
            continue;
        }
        ++profiles;
        CycleNeighbors bn(blue,n);
        OrderSet protectedNodes=OrderSet{1}|rn.masks[0]|bn.masks[0];
        bool shortcut=false;
        for (int v=1; v<n; ++v) {
            if (!(protectedNodes & (OrderSet{1} << v))
                && !rn.shortcutBlocked(v,bn) && !bn.shortcutBlocked(v,rn)) {
                shortcut=true;
                break;
            }
        }
        if (shortcut || largerShortcut(red,rn,bn,protectedNodes,n)
                     || largerShortcut(blue,bn,rn,protectedNodes,n)) {
            continue;
        }
        ++residuals;
        std::string label;
        for (int i=0; i<n; ++i) {
            label.push_back(static_cast<char>('A'+blue[i]));
        }
        if (!accept(label,blue,n)) {
            std::cerr << "Failed residual " << label << '\n';
            return false;
        }
    } while (std::next_permutation(blue.begin()+1,blue.begin()+n));
    std::cout << "augmented " << n << " path pairs " << profiles << " residuals " << residuals << '\n';
    return true;
}

using Witnesses = std::vector<std::pair<std::string,std::string>>;

bool readRanks(const std::string& order, int n, SupportOrder& ranks) {
    if (order.size()!=static_cast<std::size_t>(n-1)) {
        return false;
    }
    std::bitset<maxSupports> seen;
    for (int i=0; i<n-1; ++i) {
        int v=order[i]-'A';
        if (v<1 || v>=n || seen.test(v)) {
            return false;
        }
        seen.set(v);
        ranks[v]=i;
    }
    return true;
}

bool witnessesCover(const PortSweeps& sweeps, const Witnesses& rows, const SupportOrder& blue, int n, bool crossed) {
    FourPorts ports{1,n-1,blue[1],blue[n-1]};
    std::sort(ports.begin(),ports.end());
    OrderSet hit=0;
    int groups=0;
    for (const auto& [first,second]:rows) {
        SupportOrder a{},b{};
        if (!readRanks(first,n,a) || !readRanks(second,n,b)) {
            return false;
        }
        auto agree=[&](int i,int j){return (a[i]<a[j])==(b[i]<b[j]);};
        for (int i=1; i+1<n; ++i) {
            if (!agree(i,i+1) || agree(blue[i],blue[i+1])) {
                return false;
            }
        }
        FourPorts perm{0,1,2,3};
        std::sort(perm.begin(),perm.end(),[&](int i,int j){return a[ports[i]]<a[ports[j]];});
        hit|=sweeps.bit(perm);
        if (crossed) {
            groups|=crossedGroups(a,1,n-1,blue[1],blue[n-1]);
        }
    }
    return crossed ? groups==3 : sweeps.covers(hit);
}

bool readWitnesses(const std::string& file, std::map<std::string,Witnesses>& rows) {
    std::ifstream source(file);
    if (!source) {
        std::cerr << "Cannot read " << file << '\n';
        return false;
    }
    for (std::string line; std::getline(source,line);) {
        std::istringstream fields(line);
        std::string cycle;
        if (!(fields>>cycle) || rows.count(cycle)) {
            return false;
        }
        Witnesses witnesses;
        for (std::string a,b; fields>>a;) {
            if (!(fields>>b)) {
                return false;
            }
            witnesses.emplace_back(a,b);
        }
        if (witnesses.empty()) {
            return false;
        }
        rows.emplace(cycle,std::move(witnesses));
    }
    return true;
}

bool verifyResiduals(const PortSweeps& sweeps, const std::string& file, const std::string& supplement="") {
    std::map<std::string,Witnesses> rows;
    if (!readWitnesses(file,rows)) {
        return false;
    }
    if (!supplement.empty()) {
        std::map<std::string,Witnesses> extra;
        if (!readWitnesses(supplement,extra)) {
            return false;
        }
        for (auto& [cycle,more]:extra) {
            auto found=rows.find(cycle);
            if (found==rows.end()) {
                return false;
            }
            found->second.insert(found->second.end(),more.begin(),more.end());
        }
    }
    auto accept=[&](const std::string& label,const SupportOrder& blue,int n){
        auto part=rows.find(label);
        if (part==rows.end() || !witnessesCover(sweeps,part->second,blue,n,!supplement.empty())) {
            return false;
        }
        rows.erase(part);
        return true;
    };
    for (int n=11; n<=maxSupports; ++n) {
        if (!scanResiduals(n,accept)) {
            return false;
        }
    }
    return rows.empty();
}
}  // namespace

int main(int argc, char** argv) {
    if (argc==3 && std::string(argv[1])=="--list-residuals") {
        int n=std::atoi(argv[2]);
        if (n<11 || n>maxSupports) {
            return 2;
        }
        return scanResiduals(n,[](const std::string& label,const SupportOrder&,int){
            std::cout << label << '\n';
            return true;
        }) ? 0 : 1;
    }
    PortSweeps sweeps;
    if (argc==3 && std::string(argv[1])=="--verify-residuals") {
        return verifyResiduals(sweeps,argv[2]) ? 0 : 1;
    }
    if (argc==4 && std::string(argv[1])=="--verify-crossed") {
        if (std::string(argv[3]).empty()) {
            return 2;
        }
        std::cout << "supports four_distinct_ends shared_ends\\n";
        return checkSize(sweeps,4,1,0,true) && checkSize(sweeps,5,3,4,true)
            && checkSize(sweeps,6,23,22,true) && checkSize(sweeps,7,177,146,true)
            && checkSize(sweeps,8,1553,1068,true) && checkSize(sweeps,9,14963,8848,true)
            && verifyResiduals(sweeps,argv[2],argv[3]) ? 0 : 1;
    }
    if (argc!=1) {
        return 2;
    }
    std::cout << "distinct sweep sets " << sweeps.visitedSets.size() << '\n';
    if (sweeps.visitedSets.size() != 192) {
        return 1;
    }
    std::cout << "supports four_distinct_ends shared_ends\n";
    return checkSize(sweeps, 7, 177, 146) && checkSize(sweeps, 8, 1553, 1068)
        && checkSize(sweeps, 9, 14963, 8848) ? 0 : 1;
}
