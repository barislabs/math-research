// Census of antichain counts, truncated at degree 17.
// Unsigned arithmetic is modulo 2^128. The Python checker establishes
// that the exact coefficients on the complete census grid fit.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

using Count = unsigned __int128;
constexpr int cap = 17;
constexpr int length = cap + 1;
using Polynomial = std::array<Count, length>;
const int binom[5][5] = {{1},{1,1},{1,2,1},{1,3,3,1},{1,4,6,4,1}};

std::string decimal(Count n) {
    if (n == 0) return "0";
    std::string result;
    while (n != 0) {
        result += char('0' + n % 10);
        n /= 10;
    }
    std::reverse(result.begin(), result.end());
    return result;
}

struct Height {
    int ix;
    std::vector<int> eligibleSteps;
};

int main() {
    std::cout << "0 0 1";
    for (int k = 1; k <= cap; ++k) std::cout << " 0";
    std::cout << '\n';
    for (int c = 0; c <= cap; ++c) {
        int size = c + 1;
        std::array<int,4> stride{size * size * size, size * size, size, 1};
        int states = size * size * size * size;
        std::vector<Height> heights;
        std::vector<Polynomial> previous(states), next(states);
        for (int x=0; x<=c; ++x) for (int y=0; y<=x; ++y)
        for (int z=0; z<=x; ++z) for (int w=0; w<=std::min(y,z); ++w) {
            Height h{x*stride[0]+y*stride[1]+z*stride[2]+w,{}};
            if (x>std::max(y,z)) h.eligibleSteps.push_back(stride[0]);
            if (y>w) h.eligibleSteps.push_back(stride[1]);
            if (z>w) h.eligibleSteps.push_back(stride[2]);
            if (w>0) h.eligibleSteps.push_back(stride[3]);
            previous[h.ix][h.eligibleSteps.size()]=1;
            heights.push_back(h);
        }
        for (int b=1; b<=cap; ++b) {
            if (b>=c) {
                Polynomial total{};
                for (const auto& h:heights) for (int k=0; k<=cap; ++k)
                    total[k]+=previous[h.ix][k];
                std::cout << c << ' ' << b;
                for (Count v:total) std::cout << ' ' << decimal(v);
                std::cout << std::endl;
            }
            if (b==cap) break;
            // Multidimensional prefix sums over valid next-slice heights.
            auto prefix=previous;
            for (int step:stride) for (int ix=0; ix<states; ++ix)
                if ((ix/step)%size>0) for (int k=0; k<=cap; ++k)
                    prefix[ix][k]+=prefix[ix-step][k];
            for (const auto& h:heights) {
                auto &res=next[h.ix];
                res.fill(0);
                int E=h.eligibleSteps.size();
                // Expand the product of 1 + (t-1)[k_i < h_i].
                for (int subset=0; subset<(1<<E); ++subset) {
                    int j=__builtin_popcount((unsigned)subset);
                    int source=h.ix;
                    for (int bit=0; bit<E; ++bit)
                        if (subset&(1<<bit)) source-=h.eligibleSteps[bit];
                    for (int delta=0; delta<=j; ++delta) {
                        Count factor=binom[j][delta];
                        if ((j-delta)%2==1) factor=Count(0)-factor;
                        for (int k=delta; k<=cap; ++k)
                            res[k]+=factor*prefix[source][k-delta];
                    }
                }
            }
            previous.swap(next);
        }
    }
}
