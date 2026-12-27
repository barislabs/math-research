// SPDX-License-Identifier: Apache-2.0
// Original counter code. See NOTICE-CXX.md.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>

using Key = std::uint64_t;
using Count = unsigned __int128;
constexpr int colors = 6;
constexpr int qbits = 4;
constexpr int low_bits = colors * qbits;

std::string decimal(Count x) {
    std::string out;
    do {
        out.push_back('0' + (x % 10));
        x /= 10;
    } while (x);
    std::reverse(out.begin(),out.end());
    return out;
}

void add(Count &a, Count b) {
    if (b > ~static_cast<Count>(0)-a) throw std::overflow_error("exact count exceeds 128 bits");
    a+=b;
}

int main(int argc, char **argv) {
    if (argc != 2) throw std::runtime_error("expected degree");
    const int maximum=std::stoi(argv[1]);
    if (maximum < 1 || maximum > 14) throw std::runtime_error("unsupported rank budget");
    Key start=0;
    for (int i=0;i<colors;++i) start|=Key(1)<<(qbits*i);
    std::unordered_map<Key,Count> states{{start,1}};
    std::cout << "0 0 0 1\n";
    for (int k=1;k<=maximum;++k) {
        const auto started=std::chrono::steady_clock::now();
        std::unordered_map<Key,Count> next;
        if (k<maximum) next.reserve(states.size()*2);
        Count sums[15][15]{};
        for (const auto &[key,count]:states) {
            std::array<int,colors> q{};
            for (int i=0;i<colors;++i) q[i]=(key>>(qbits*i))&15;
            int last=(key>>low_bits)&7,u=(key>>(low_bits+3))&15,v=(key>>(low_bits+7))&15;
            for (int color=0;color<colors;++color) {
                const bool reuse_row=u>0&&color+1>last;
                const int ties=std::min(q[color]-1,v);
                const auto row_count=[&](int nr, int nv, Count n) {
                    add(sums[nr][nv],n);
                    if (reuse_row)add(sums[nr-1][nv],n);
                };
                row_count(u+1,v,count*ties);
                row_count(u+1,v+1,count*q[color]);
                if (k==maximum) continue;
                for (int new_rank=0;new_rank<=1;++new_rank) {
                    for(int rank=1;rank<=(new_rank?q[color]:ties);++rank) {
                        Key basic=Key(color+1)<<low_bits;
                        basic|=Key(v+new_rank)<<(low_bits+7);
                        for (int i=0;i<colors;++i) {
                            const int z=i>=color?std::min(rank,q[i]):q[i]+(new_rank&&q[i]>=rank);
                            if (z<1||z>15) throw std::overflow_error("packed rank range");
                            basic|=Key(z)<<(qbits*i);
                        }
                        add(next[basic|(Key(u+1)<<(low_bits+3))],count);
                        if(reuse_row)add(next[basic|(Key(u)<<(low_bits+3))],count);
                    }
                }
            }
        }
        for(int u=0;u<=k;++u) for(int v=0;v<=k;++v) {
            if (sums[u][v]!=sums[v][u]) throw std::runtime_error("rank symmetry");
            if (sums[u][v])std::cout << k<<" "<<u<<" "<<v<<" "<<decimal(sums[u][v])<<"\n";
        }
        std::cout << std::flush;
        states=std::move(next);
        std::cerr << "degree "<<k<<" pending states "<<states.size()<<" seconds "
            <<std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()<<"\n";
    }
}
