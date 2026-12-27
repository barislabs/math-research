// SPDX-License-Identifier: Apache-2.0
// Original counter code. See NOTICE-CXX.md.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>

using Key = std::uint64_t;
using Count = unsigned __int128;
constexpr int degree = 14;

void add(Count &a, Count b) {
    if (b > ~static_cast<Count>(0)-a) throw std::overflow_error("exact count exceeds 128 bits");
    a+=b;
}

std::string decimal(Count x) {
    std::string out;
    do {
        out.push_back('0' + (x % 10));
        x /= 10;
    } while (x);
    std::reverse(out.begin(),out.end());
    return out;
}

int main() {
    std::unordered_map<Key,Count> states{{0,1}};
    std::cout << "0 0 1\n";
    for (int k=1;k<=degree;++k) {
        std::unordered_map<Key,Count> next;
        if(k<degree)next.reserve(states.size()*2);
        Count sums[degree+1]{};
        for (const auto &[key,count]:states) {
            std::array<int,degree> q{};
            int c=0;
            for(Key x=key;x;x>>=4)q[c++]=x&15;
            for(int color=0;color<=c;++color) {
                for(int new_color=0;new_color<=1;++new_color) {
                    if(!new_color&&color==c)continue;
                    const int cap=new_color?(color==0?k:q[color-1]):q[color];
                    add(sums[c+new_color],count*cap);
                    if(k==degree)continue;
                    for(int rank=1;rank<=cap;++rank) {
                        Key out=0;
                        for(int i=0;i<color;++i) {
                            const int z=q[i]+(q[i]>=rank);
                            if(z<1||z>15)throw std::overflow_error("packed rank range");
                            out|=Key(z)<<(4*i);
                        }
                        if(new_color)out|=Key(rank)<<(4*color);
                        for(int i=color;i<c;++i)
                            out|=Key(std::min(rank,q[i]))<<(4*(i+new_color));
                        add(next[out],count);
                    }
                }
            }
        }
        for(int c=0;c<=k;++c)if(sums[c])std::cout << k << ' ' << c << ' ' << decimal(sums[c]) << '\n';
        std::cout<<std::flush;
        states=std::move(next);
        std::cerr << "degree "<<k<<" pending states "<<states.size()<<"\n";
    }
}
