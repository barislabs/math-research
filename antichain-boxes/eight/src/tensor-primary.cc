#ifdef NDEBUG
#error "Certificate checkers require enabled assertions"
#endif

#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <tuple>
#include <vector>

using Z=mpz_class;
constexpr int degree=13, n=43, order=7, start=8;
using Table=std::vector<Z>;

struct Type { std::array<int,3> ranks; Z count; };
using Types=std::array<std::vector<Type>,degree+1>;
using Coeff=std::array<Z,degree+1>;
int off(int i,int j,int k){return (i*n+j)*n+k;}

Z determinant(std::array<std::array<Z,order>,order> a) {
    Z previous=1;
    int sign=1;
    for(int i=0;i<order-1;++i){
        int pivot=i;
        while(pivot<order && a[pivot][i]==0)++pivot;
        if(pivot==order)return 0;
        if(pivot!=i){std::swap(a[pivot],a[i]);sign=-sign;}
        const Z fixed=a[i][i];
        for(int j=i+1;j<order;++j)for(int k=i+1;k<order;++k){
            Z z=fixed*a[j][k]-a[j][i]*a[i][k];
            if(i){assert(mpz_divisible_p(z.get_mpz_t(),previous.get_mpz_t()));
                  mpz_divexact(z.get_mpz_t(),z.get_mpz_t(),previous.get_mpz_t());}
            a[j][k]=std::move(z);
        }
        previous=fixed;
    }
    return sign*a.back().back();
}

Z hankel(const Coeff &f,int a,int b,int c,const Z &scale){
    Coeff moment,scaled;
    for(int i=1;i<=degree;++i) {
        moment[i]=(i%2?i:-i)*f[i];
        for(int j=1;j<i;++j){
            if(j%2)moment[i]+=f[j]*moment[i-j];
            else moment[i]-=f[j]*moment[i-j];
        }
        scaled[i]=scale*moment[i];
        assert(mpz_divisible_ui_p(scaled[i].get_mpz_t(),a*b*c));
        scaled[i]/=a*b*c;
    }
    std::array<std::array<Z,order>,order> h;
    for(int i=0;i<order;++i)for(int j=0;j<order;++j)h[i][j]=scaled[i+j+1];
    return determinant(h);
}
void diff(Table &v,int axis){
    for(int d=1;d<n;++d)for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int k=n-1;k>=d;--k){
        const int p=axis==0?off(k,i,j):axis==1?off(i,k,j):off(i,j,k);
        const int step=axis==0?n*n:axis==1?n:1;
        v[p]-=v[p-step];
    }
}

int main() {
    Types group;
    std::ifstream input("all-types.txt");
    int d,a,b,c;
    Z count;
    while(input>>d>>a>>b>>c>>count){
        assert(0<=d&&d<=degree&&0<=a&&a<=b&&b<=c&&c<=d&&count>0);
        std::array<int,3> z{a,b,c};
        do {group[d].push_back({z,count});}while(std::next_permutation(z.begin(),z.end()));
    }
    assert(input.eof()&&group[0].size()==1&&!group[13].empty());
    Z scale;
    mpz_fac_ui(scale.get_mpz_t(),degree);
    scale=scale*scale*scale;
    std::array<Coeff,n> choose;
    for(int i=0;i<n;++i)for(int k=0;k<=degree;++k)mpz_bin_uiui(choose[i][k].get_mpz_t(),start+i,k);
    // Independent compatibility slice at a=7, with both other axes anchored at 7.
    {
        std::array<Z,n*n> cells;
        for(int i=0;i<n;++i)for(int j=i;j<n;++j) {
            Coeff f;
            for(int d0=0;d0<=degree;++d0)for(const auto &t:group[d0]){
                const auto [x,y,z]=t.ranks;
                Z nx,ny,nz;
                mpz_bin_uiui(nx.get_mpz_t(),7,x);
                mpz_bin_uiui(ny.get_mpz_t(),7+i,y);
                mpz_bin_uiui(nz.get_mpz_t(),7+j,z);
                f[d0]+=t.count*(nx*ny*nz);
            }
            cells[i*n+j]=cells[j*n+i]=hankel(f,7,7+i,7+j,scale);
        }
        for(int d0=1;d0<n;++d0)for(int i=n-1;i>=d0;--i)for(int j=0;j<n;++j)
            cells[i*n+j]-=cells[(i-1)*n+j];
        for(int d0=1;d0<n;++d0)for(int j=n-1;j>=d0;--j)for(int i=0;i<n;++i)
            cells[i*n+j]-=cells[i*n+j-1];
        std::ofstream which("a7-newton.txt");
        for(const auto &x:cells)which<<x<<char(10);
    }
    Table values(n*n*n);
    unsigned tested=0,positives=0,zeros=0;
    std::ofstream positive("positive-values.tsv");
    for(int i=0;i<n;++i){
        for(int j=i;j<n;++j) {
            std::array<Coeff,degree+1> prefix;
            for(int k=0;k<=degree;++k)for(const auto &t:group[k]){
                const auto [x,y,z]=t.ranks;
                prefix[k][z]+=t.count*(choose[i][x]*choose[j][y]);
            }
            for(int k=j;k<n;++k){
                Coeff f;
                for(int d0=0;d0<=degree;++d0)for(int z=0;z<=d0;++z)
                    f[d0]+=prefix[d0][z]*choose[k][z];
                const Z value=hankel(f,start+i,start+j,start+k,scale);
                std::array<int,3> ids{i,j,k};
                do{values[off(ids[0],ids[1],ids[2])]=value;}while(std::next_permutation(ids.begin(),ids.end()));
                ++tested;
                if(value>=0){
                    positive<<start+i<<' '<<start+j<<' '<<start+k<<' '<<mpz_sgn(value.get_mpz_t())<<'\n';
                    positives+=value>0;zeros+=value==0;
                }
            }
        }
        std::cerr<<"first-axis "<<start+i<<" checks "<<tested<<'\n';
    }
    const Z corner=values[0];
    for(int dim=0;dim<3;++dim)diff(values,dim);
    unsigned pos=0,neg=0,zero=0;
    std::ofstream out("newton.txt"), sign("newton-nonnegative.tsv");
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)for(int k=0;k<n;++k){
        const auto &v=values[off(i,j,k)];
        assert(v==values[off(j,i,k)] && v==values[off(i,k,j)]);
        out<<v<<'\n';
        if(v<0)++neg;
        else if(v>0){
            ++pos;
            sign<<i<<' '<<j<<' '<<k<<'\n';
        } else ++zero;
    }
    assert(corner==values[0]&&tested==14190);
    std::cout<<"{\"sortedGridEvaluations\":"<<tested<<",\"positiveValues\":"<<positives<<",\"zeroValues\":"<<zeros
             <<",\"positiveNewton\":"<<pos<<",\"negativeNewton\":"<<neg<<",\"zeroNewton\":"<<zero
             <<",\"constantSign\":"<<mpz_sgn(corner.get_mpz_t())<<"}\n";
}
