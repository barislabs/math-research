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
constexpr int colors = 7;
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

using Totals = Count[15][15];

void print_degree(int degree, const Totals &sums) {
    for (int u=0;u<=degree;++u) for (int v=0;v<=degree;++v) {
        if (sums[u][v]!=sums[v][u]) throw std::runtime_error("rank symmetry");
        if (sums[u][v]) std::cout << degree << " " << u << " " << v << " " << decimal(sums[u][v]) << "\n";
    }
    std::cout << std::flush;
}

void scaled_add(Count &sum, Count count, unsigned multiplier) {
    Count product;
    if (__builtin_mul_overflow(count, static_cast<Count>(multiplier), &product))
        throw std::overflow_error("rank pair count exceeds 128 bits");
    add(sum, product);
}

int triangular(int n) { return n*(n+1)/2; }

void final_layers(const std::unordered_map<Key,Count> &states,int start,bool both) {
    Totals one{},two{};
    const auto began=std::chrono::steady_clock::now();
    for (const auto &[key,count]:states) {
        std::array<int,colors> q{};
        for (int i=0;i<colors;++i) q[i]=(key>>(qbits*i))&15;
        if (!std::is_sorted(q.begin(),q.end(),std::greater<int>()))
            throw std::runtime_error("rank bounds not monotone");
        int last=(key>>low_bits)&7,u=(key>>(low_bits+3))&15,v=(key>>(low_bits+7))&15;
        unsigned final_counts[3][3]{};
        for(int i=0;i<colors;++i) {
            const bool reuse=u>0&&i+1>last;
            for(int t=0;t<2;++t) {
                const int n=q[i]-1+t;
                scaled_add(one[u+1][v+t],count,n);
                if(reuse) scaled_add(one[u][v+t],count,n);
                if(!both||n==0) continue;
                for(int j=0;j<colors;++j) for(int z=0;z<2;++z) {
                    const int pairs=j<i?n*(q[j]+t-1+z):
                        triangular(n)-triangular(std::max(n-q[j],0))-n*(1-z);
                    if(pairs<0) throw std::runtime_error("negative rank multiplicity");
                    final_counts[2][t+z]+=pairs;
                    if(reuse) final_counts[1][t+z]+=pairs;
                    if(j>i) final_counts[1][t+z]+=pairs;
                    if(reuse&&j>i) final_counts[0][t+z]+=pairs;
                }
            }
        }
        if(both) for(int du=0;du<3;++du) for(int dv=0;dv<3;++dv)
            scaled_add(two[u+du][v+dv],count,final_counts[du][dv]);
    }
    print_degree(start+1,one);
    if(both)print_degree(start+2,two);
    std::cerr << "streamed from degree " << start << " states " << states.size()
              << " seconds " << std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count() << "\n";
}

int main(int argc, char **argv) {
    if (argc != 3) throw std::runtime_error("expected degree");
    const int maximum=std::stoi(argv[1]);
    const int stream=std::stoi(argv[2]);
    if(stream!=1&&stream!=2) throw std::runtime_error("expected one or two streamed layers");
    if (maximum < 1 || maximum > 14 || stream > maximum) {
        std::cerr << "unsupported rank budget\n";
        return 2;
    }
    Key start=0;
    for (int i=0;i<colors;++i) start|=Key(1)<<(qbits*i);
    std::unordered_map<Key,Count> states{{start,1}};
    std::cout << "0 0 0 1\n";
    for (int k=1;k<=maximum-stream;++k) {
        const auto started=std::chrono::steady_clock::now();
        std::unordered_map<Key,Count> next;
        next.reserve(states.size()*2);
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
        print_degree(k,sums);
        states=std::move(next);
        std::cerr << "degree "<<k<<" pending states "<<states.size()<<" seconds "
            <<std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()<<"\n";
    }
    final_layers(states,maximum-stream,stream==2);
}
