// Exhaustive finite check for the rumor sequence conjecture, OEIS A177356.
// Build with:  g++ -std=c++17 -O3 -fopenmp RumorSweep.cpp -o sweep
// Run with:   ./sweep
// A C++ computation is separate from the smaller proof checked in Lean.
//
// For offsets 1 <= n <= N and base b > N, reaching modulus b gives zero.
// Otherwise let M be the first multiple of b above N. Any start, even an
// arbitrary integer, has produced a remainder in [0,M) divisible by b
// at that modulus. Advance ALL positive multiples together. It is safe
// to discard zeros and merge equal states at the same modulus.
// Failure to empty a row before the cutoff is inconclusive, not a refutation.

#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using u64 = std::uint64_t;
constexpr unsigned N = 100000;
constexpr u64 limit = 1000000000000ULL;
static_assert(N < UINT64_MAX / limit, "base times remainder must fit in 64 bits");

struct Result {
    u64 last = 0;
    u64 work = 0;
    std::size_t remaining = 0;
};

Result check_base(unsigned b, std::vector<unsigned>& seen) {
    const unsigned start = (N/b + 1)*b;
    std::vector<u64> states;
    for (unsigned x = b; x < start; x += b)
        states.push_back(x);

    u64 m = start, work = 0;
    // Use an indexed set for large rows and sorting for small rows.
    // The array is kept private to one thread and reset between bases.
    if (states.size() > 16)
        seen.assign(4*start+1, 0);
    while (states.size() > 1 && m < limit) {
        ++m;
        work += states.size();
        const bool indexed = states.size() > 16 && m < seen.size();
        std::size_t count = 0;
        for (u64 value : states) {
            const u64 y = (value*b) % m;
            if (y == 0) continue;
            if (indexed) {
                if (seen[y] == m) continue;
                seen[y] = static_cast<unsigned>(m);
            }
            states[count++] = y;
        }
        states.resize(count);
        if (!indexed && count > 1) {
            std::sort(states.begin(), states.end());
            states.erase(std::unique(states.begin(), states.end()), states.end());
        }
    }
    if (states.size() == 1) {
        u64 x = states.front();
        const u64 first = m;
        while (x && m < limit) {
            ++m;
            x = (x*b) % m;
        }
        work += m - first;
        if (x == 0) states.clear();
    }
    return {m, work, states.size()};
}

int main() {
    std::vector<Result> results(N+1);
    #pragma omp parallel num_threads(5)
    {
        std::vector<unsigned> seen;
        #pragma omp for schedule(dynamic, 16)
        for (int b = 2; b <= static_cast<int>(N); ++b)
            results[b] = check_base(b, seen);
    }
    u64 total = 0;
    unsigned worst = 2, failures = 0;
    for (unsigned b = 2; b <= N; ++b) {
        const auto& r = results[b];
        total += r.work;
        if (r.last > results[worst].last) worst = b;
        if (r.remaining || !r.last) {
            ++failures;
            std::cerr << "Unresolved base " << b << " at modulus " << r.last << '\n';
        }
    }
    if (failures) return 1;
    std::cout << "Verified all offsets through " << N << " for every base b >= 2 and every seed.\n"
              << "Transitions checked: " << total << "\n"
              << "Latest exhaustion among tested rows: b = " << worst
              << ", modulus = " << results[worst].last << "\n";
}
