#ifdef NDEBUG
#error "Certificate checkers require enabled assertions"
#endif

// SPDX-License-Identifier: Apache-2.0
// Exact three-axis compressed counts for a small bounded scout.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <deque>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Key=std::uint64_t;
using Count=unsigned __int128;
constexpr int cap=12;
constexpr int maxDegree=14;
constexpr std::size_t stateBudget=1000000;
constexpr int aShift=48, bShift=52, cShift=56, lastShift=60;

void add(Count &total,Count n) {
    if (__builtin_add_overflow(total,n,&total)) throw std::overflow_error("exact count");
}
Count scaled(Count n,int multiplier) {
    if(multiplier<0) throw std::runtime_error("negative multiplier");
    Count result;
    if(__builtin_mul_overflow(n,Count(multiplier),&result)) throw std::overflow_error("rank multiplicity");
    return result;
}
struct State {std::array<int,cap> q{}; int a=0,b=0,c=0,last=-1;};
struct Label {int i, fresh, bound;};
using Totals=std::map<std::array<int,3>,Count>;

Key encode(const State &s) {
    if(s.a<0||s.a>cap||s.b<0||s.b>cap||s.c<0||s.c>cap||s.last < -1||s.last>=cap)
        throw std::overflow_error("packed state");
    Key key=(Key(s.a)<<aShift)|(Key(s.b)<<bShift)|(Key(s.c)<<cShift)|(Key(s.last+1)<<lastShift);
    for (int i=0;i<s.a;++i) {
        if(s.q[i]<1||s.q[i]>15) throw std::overflow_error("packed rank");
        key|=Key(s.q[i])<<(4*i);
    }
    return key;
}
State decode(Key k) {
    State s;
    s.a=(k>>aShift)&15;s.b=(k>>bShift)&15;s.c=(k>>cShift)&15;s.last=int((k>>lastShift)&15)-1;
    for(int i=0;i<s.a;++i)s.q[i]=(k>>(4*i))&15;
    return s;
}
std::vector<Label> choices(const State &s) {
    std::vector<Label> result;
    for(int i=0;i<s.a;++i)result.push_back({i,0,s.q[i]});
    for(int i=0;i<=s.a;++i)result.push_back({i,1,i?s.q[i-1]:s.c+1});
    return result;
}
bool possible(int a,int b,int c,int remaining) {
    return b+remaining>=a && c+remaining>=std::max(a,b);
}
void total(Totals &t,int minimum,int a,int b,int c,Count n) {
    if(n&&minimum<=a&&a<=b&&b<=c)add(t[{a,b,c}],n);
}
int triangular(int n){return n*(n+1)/2;}
int pairCount(const State &s,const Label &one,int j,int fresh,int t,int z) {
    const int n=one.bound-1+t, p=j-fresh;
    if(p<0)return n*(s.c+t+z);
    if(p<one.i)return n*(s.q[p]+t-1+z);
    if(p==one.i)return triangular(n)-n*(1-z);
    return triangular(n)-triangular(std::max(n-s.q[p-one.fresh],0))-n*(1-z);
}
std::string printCount(Count n) {
    std::string s;
    do{s.push_back('0'+int(n%10));n/=10;}while(n);
    std::reverse(s.begin(),s.end());
    return s;
}

using Weight=std::uint64_t;
using Tape=std::array<Weight,maxDegree+1>;
using TotalsByLabel=std::array<Tape,cap+2>;

void plus(Weight &a,Weight b) {
    if (__builtin_add_overflow(a,b,&a)) throw std::overflow_error("materialized count");
}

struct Slice {
    int degree, lowA, highA, highC;
    bool can(int a,int b,int c,int remain) const {
        const int first=std::max({a,lowA,1});
        const int second=std::max(first,b);
        const int third=std::max(second,c);
        return first<=highA && first<=a+remain && second<=b+remain &&
            third<=c+remain && third<=highC;
    }
};

struct Group { std::array<std::uint32_t,cap+1> offset{}; };

struct Layer {
    std::unordered_map<Key,Group> groups;
    std::deque<Weight> weights;
    std::size_t nonzero=0;
};

void checkGroup(const State &s,int k) {
    if(!s.a) { if(k)throw std::runtime_error("empty occupied axis"); return; }
    if(s.q[s.a-1]!=1)throw std::runtime_error("last minimum");
    for(int i=0;i<s.a;++i) {
        if(s.q[i]>k-i || s.q[i]>s.c || (i>0&&s.q[i-1]<s.q[i]))
            throw std::runtime_error("unreachable minimum profile");
    }
}

void insertWeights(Layer &next,Key key,int last,int lo,int hi,const Tape &adds) {
    if(std::none_of(adds.begin()+lo,adds.begin()+hi+1,[](Weight n){return n!=0;}))return;
    auto &g=next.groups[key];
    auto &at=g.offset[last+1];
    if(!at) {
        if(next.weights.size()>std::numeric_limits<std::uint32_t>::max()/2)
            throw std::overflow_error("profile offsets");
        at=static_cast<std::uint32_t>(next.weights.size()+1);
        next.weights.resize(next.weights.size()+hi-lo+1,0);
    }
    for(int b=lo;b<=hi;++b)if(adds[b]) {
        auto &to=next.weights[at-1+b-lo];
        if(!to)++next.nonzero;
        plus(to,adds[b]);
    }
}

int lowRow(int a,int left) {return std::max(1,a-left);}
int highRow(int k,int c,int left) {return std::min(k,c+left);}

void weightSums(const Layer &layer,const Group &g,const State &s,int k,int remain,
                TotalsByLabel &prefix,Tape &all) {
    const int lo=k?lowRow(s.a,remain):0, hi=k?highRow(k,s.c,remain):0;
    for(int slot=0;slot<=s.a;++slot) {
        prefix[slot+1]=prefix[slot];
        if(!g.offset[slot])continue;
        if(slot && !(s.q[slot-1] < (slot==1?s.c+1:s.q[slot-2])))
            throw std::runtime_error("last label is not a strict drop");
        for(int b=lo;b<=hi;++b)plus(prefix[slot+1][b],layer.weights[g.offset[slot]-1+b-lo]);
    }
    all=prefix[s.a+1];
}

Tape rowOptions(const TotalsByLabel &prefix,const Tape &all,int i,int depth) {
    Tape result{};
    for(int b=0;b<depth;++b) {
        plus(result[b+1],all[b]);
        if(b)plus(result[b],prefix[i+1][b]);
    }
    return result;
}

int main(int argc,char **argv) {
    if(argc!=4 && argc!=5)return 2;
    const int D=std::stoi(argv[1]), low=std::stoi(argv[2]), high=std::stoi(argv[3]);
    const int highC=argc==5?std::stoi(argv[4]):D;
    if(D<3||D>13||low<1||low>high||high>D||highC>D||highC<low)return 2;
    const Slice slice{D,low,high,highC};
    try {
        Layer layer;
        Tape initial{};initial[0]=1;
        insertWeights(layer,encode(State{}),-1,0,0,initial);
        for(int k=1;k<=D-2;++k) {
            Layer next;
            for(const auto &[raw,g]:layer.groups) {
                const State s=decode(raw);
                checkGroup(s,k-1);
                TotalsByLabel ranges{}; Tape all{};
                weightSums(layer,g,s,k-1,D-k+1,ranges,all);
                for(const auto &label:choices(s)) {
                    const auto row=rowOptions(ranges,all,label.i,k);
                    for(int fresh=0;fresh<=1;++fresh) {
                        const int a=s.a+label.fresh,c=s.c+fresh;
                        const int lo=lowRow(a,D-k),hi=highRow(k,c,D-k);
                        if(lo>hi)continue;
                        Tape valid{};
                        bool any=false;
                        for(int b=lo;b<=hi;++b) if(row[b]&&slice.can(a,b,c,D-k)) {
                            any=true;valid[b]=row[b];
                        }
                        if(!any)continue;
                        for(int r=1;r<=label.bound-1+fresh;++r) {
                            State after=s;
                            after.a=a;after.c=c;
                            for(int j=0;j<s.a;++j) {
                                const int pos=j+(label.fresh&&j>=label.i);
                                after.q[pos]=pos<label.i?s.q[j]+int(fresh&&s.q[j]>=r):std::min(r,s.q[j]);
                            }
                            if(label.fresh)after.q[label.i]=r;
                            checkGroup(after,k);
                            insertWeights(next,encode(after),label.i,lo,hi,valid);
                        }
                    }
                }
            }
            layer=std::move(next);
            std::cerr<<"degree "<<k<<" groups "<<layer.groups.size()<<" weights "<<layer.nonzero
                     <<" slots "<<layer.weights.size()<<'\n';
        }
        Count totals[maxDegree+1][maxDegree+1][maxDegree+1]{};
        for(const auto &[raw,g]:layer.groups) {
            const State s=decode(raw);
            TotalsByLabel ranges{};Tape all{};
            weightSums(layer,g,s,D-2,2,ranges,all);
            for(const auto &i:choices(s)) {
                const int a=s.a+i.fresh;
                if(a+1<low||a>high)continue;
                const Tape row=rowOptions(ranges,all,i.i,D-1);
                for(int t=0;t<2;++t)for(int f=0;f<2;++f) {
                    if(a+f<low||a+f>high)continue;
                    for(int z=0;z<2;++z) {
                        const int c=s.c+t+z;
                        if(c>highC||a+f>c)continue;
                        int freshWays=0,reuseWays=0;
                        for(int j=0;j<a+f;++j) {
                            const int ways=pairCount(s,i,j,f,t,z);
                            if(ways<0)throw std::runtime_error("negative rank multiplicity");
                            freshWays+=ways;
                            if(j>i.i)reuseWays+=ways;
                        }
                        for(int b=a+f;b<=c;++b) {
                            add(totals[a+f][b][c],scaled(row[b-1],freshWays));
                            add(totals[a+f][b][c],scaled(row[b],reuseWays));
                        }
                    }
                }
            }
        }
        for(int a=low;a<=high;++a)for(int b=a;b<=highC;++b)for(int c=b;c<=highC;++c) {
            const Count n=totals[a][b][c];
            if(n)std::cout<<D<<' '<<a<<' '<<b<<' '<<c<<' '<<printCount(n)<<'\n';
        }
    } catch(const std::bad_alloc &) {
        std::cerr<<"address space cap hit\n";
        return 3;
    }
}
