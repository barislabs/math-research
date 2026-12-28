#ifdef NDEBUG
#error "Certificate checkers require enabled assertions"
#endif

#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Integer = mpz_class;
constexpr int degree = 13;
constexpr int side = 43;
constexpr int order = 7;
using Point = std::array<int, 3>;
using BinomialRow = std::array<Integer, side>;
using Coefficients = std::array<Integer, degree+1>;

void require(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}
Integer power(const Integer &x, unsigned exponent) {
    Integer value;
    mpz_pow_ui(value.get_mpz_t(), x.get_mpz_t(), exponent);
    return value;
}
Integer choose(unsigned n, unsigned k) {
    Integer value;
    mpz_bin_uiui(value.get_mpz_t(), n, k);
    return value;
}
Integer factorial(unsigned n) {
    Integer value;
    mpz_fac_ui(value.get_mpz_t(), n);
    return value;
}
Integer divide(const Integer &numerator, const Integer &denominator) {
    require(denominator != 0 && mpz_divisible_p(numerator.get_mpz_t(), denominator.get_mpz_t()),
            "Nonintegral scale or partition weight");
    Integer result;
    mpz_divexact(result.get_mpz_t(), numerator.get_mpz_t(), denominator.get_mpz_t());
    return result;
}
std::size_t index(const Point &p) {
    return (p[0]*side+p[1])*side+p[2];
}

struct CountRow { int k; Point ranks; Integer count; };
struct Partition { std::vector<std::pair<int,int>> parts; Integer weight; };

void partitions(int total, int remaining, int minimum, std::vector<int> &parts,
                std::vector<Partition> &result) {
    if (!remaining) {
        Partition term;
        Integer divisor = 1;
        for (int i=0; i<static_cast<int>(parts.size());) {
            int next = i+1;
            while (next<static_cast<int>(parts.size()) && parts[next]==parts[i]) ++next;
            term.parts.emplace_back(parts[i], next-i);
            divisor *= factorial(next-i);
            i = next;
        }
        term.weight = divide(total*factorial(parts.size()-1), divisor);
        if ((total+parts.size()) % 2) term.weight = -term.weight;
        result.push_back(std::move(term));
        return;
    }
    for (int j=minimum; j<=remaining; ++j) {
        parts.push_back(j);
        partitions(total, remaining-j, j, parts, result);
        parts.pop_back();
    }
}

Integer determinant(const Coefficients &moments) {
    std::array<Integer,1<<order> weights{};
    weights[0]=1;
    for (unsigned mask=1; mask<weights.size(); ++mask) {
        const int row=__builtin_popcount(mask)-1;
        for (int col=0; col<order; ++col) {
            if (!(mask & (1u<<col))) continue;
            const unsigned previous=mask^(1u<<col);
            const Integer term=weights[previous]*moments[row+col+1];
            if (__builtin_popcount(previous>>(col+1))%2) weights[mask]-=term;
            else weights[mask]+=term;
        }
    }
    return weights.back();
}

using Terms = std::array<std::vector<Partition>,degree+1>;

Coefficients partition_moments(const Coefficients &coefficients, const Terms &terms) {
    std::array<Coefficients,degree+1> powers{};
    for (int j=1; j<=degree; ++j) {
        powers[j][0]=1;
        for (int m=1; m<=degree/j; ++m) powers[j][m]=powers[j][m-1]*coefficients[j];
    }
    Coefficients moments{};
    for (int d=1; d<=degree; ++d) {
        for (const auto &part:terms[d]) {
            Integer term=part.weight;
            for (const auto &[j,m]:part.parts) term*=powers[j][m];
            moments[d]+=term;
        }
    }
    return moments;
}

Integer scale_at(const Integer &unscaled, const Integer &scale, const Point &p) {
    const Integer product=Integer(p[0])*p[1]*p[2];
    return divide(scale*unscaled,power(product,7));
}

Integer direct_at(const Point &p, const std::vector<CountRow> &rows,
                  const Terms &terms, const Integer &scale) {
    Coefficients coefficients{};
    for (const auto &r:rows) {
        if (r.k) coefficients[r.k]+=r.count*choose(p[0],r.ranks[0])*
            choose(p[1],r.ranks[1])*choose(p[2],r.ranks[2]);
    }
    return scale_at(determinant(partition_moments(coefficients,terms)),scale,p);
}

Integer newton_at(const Point &p,const std::vector<Integer> &values) {
    std::array<BinomialRow,3> b{};
    for(int a=0; a<3; ++a) {
        for(int i=0; i<side; ++i) b[a][i]=choose(p[a]-8,i);
    }
    Integer result=0;
    for(int i=0; i<side; ++i) for(int j=0; j<side; ++j) {
        if (b[0][i]==0 || b[1][j]==0) continue;
        Integer zsum=0;
        for(int k=0; k<side; ++k) {
            zsum+=values[index({i,j,k})]*b[2][k];
        }
        result+=b[0][i]*b[1][j]*zsum;
    }
    return result;
}

void positive_control(const Terms &terms) {
    Coefficients f{};
    f[0]=1;
    Integer wanted=1;
    for(unsigned j=1;j<=7;++j) {
        for(unsigned k=j;k>0;--k) f[k]+=j*f[k-1];
        wanted*=j;
        for(unsigned i=1;i<j;++i) wanted*=(j-i)*(j-i);
    }
    require(wanted>0&&determinant(partition_moments(f,terms))==wanted,"Positive Vandermonde control failed");
}

void held_controls(const std::vector<Integer> &values,const std::vector<CountRow> &rows,
                   const Terms &terms,const Integer &scale) {
    std::ifstream file("held.txt");
    require(file.good(),"Cannot open held controls");
    const std::array<Point,4> points{{{51,8,9},{9,14,55},{52,53,54},{8,8,64}}};
    for (const Point &p:points) {
        Point saved;
        Integer expected;
        require(bool(file>>saved[0]>>saved[1]>>saved[2]>>expected)&&saved==p,"Held point inventory mismatch");
        const Integer direct=direct_at(p,rows,terms,scale);
        require(direct==expected&&direct<0&&newton_at(p,values)==expected,"Held off-grid comparison failed");
    }
    std::string extra;
    require(!(file>>extra)&&file.eof(),"Trailing held controls");
}

void invert_and_shift(std::vector<Integer> &values, int axis,
                      const std::array<BinomialRow,side> &inverse) {
    for (int a=0; a<side; ++a) {
        for (int b=0; b<side; ++b) {
            Point p{};
            p[(axis+1)%3]=a;
            p[(axis+2)%3]=b;
            BinomialRow line{};
            for (int i=0; i<side; ++i) {
                p[axis]=i;
                line[i]=values[index(p)];
            }
            BinomialRow at_seven{};
            for (int i=0; i<side; ++i) {
                for (int j=0; j<=i; ++j) at_seven[i]+=inverse[i][j]*line[j];
            }
            for (int i=0; i<side; ++i) {
                p[axis]=i;
                values[index(p)]=at_seven[i];
                if (i+1<side) values[index(p)]+=at_seven[i+1];
            }
        }
    }
}

int main() {
    std::ifstream counts("all-types.txt");
    require(counts.good(),"Cannot read count table");
    const std::array<int,degree+1> expected_rows{1,1,2,5,10,17,30,46,70,98,133,177,236,293};
    std::array<int,degree+1> seen_rows{};
    std::set<std::array<int,4>> seen;
    std::vector<CountRow> rows;
    for (int d; counts>>d;) {
        Point p;
        Integer weight;
        require(bool(counts>>p[0]>>p[1]>>p[2]>>weight), "Truncated rank row");
        require(d>=0 && d<=degree && p[0]>=0 && p[0]<=p[1] && p[1]<=p[2] && p[2]<=d
                && weight>0 && (d==0 ? weight==1 : p[0]>0), "Invalid rank row");
        require(seen.insert({d,p[0],p[1],p[2]}).second,"Duplicate rank row");
        seen_rows[d]++;
        do {rows.push_back({d,p,weight});} while (std::next_permutation(p.begin(),p.end()));
    }
    require(counts.eof() && seen_rows==expected_rows,"Unexpected count inventory");
    Terms terms;
    std::vector<int> parts;
    for (int d=1; d<=degree; ++d) partitions(d,d,1,parts,terms[d]);
    require(terms[13].size()==101,"Incorrect degree-13 partitions");
    std::array<Coefficients,side> binomial;
    std::array<BinomialRow,side> inverse{};
    for (int i=0; i<side; ++i) {
        for (int j=0; j<=degree; ++j) binomial[i][j]=choose(i+7,j);
        for (int j=0; j<=i; ++j) inverse[i][j]=((i-j)%2?-1:1)*choose(i,j);
    }
    const Integer scale=power(factorial(13),21);
    std::vector<Integer> values(side*side*side);
    unsigned evaluated=0;
    for (int a=0; a<side; ++a) {
        for (int b=a; b<side; ++b) {
            std::array<Coefficients,degree+1> weights{};
            for (const auto &r:rows) {
                weights[r.k][r.ranks[2]]+=r.count*binomial[a][r.ranks[0]]*binomial[b][r.ranks[1]];
            }
            for (int c=b; c<side; ++c) {
                Coefficients coefficients{};
                for (int d=1; d<=degree; ++d) {
                    for (int k=1; k<=d; ++k) coefficients[d]+=weights[d][k]*binomial[c][k];
                }
                const Point point{a+7,b+7,c+7};
                const Integer value=scale_at(determinant(partition_moments(coefficients,terms)),scale,point);
                Point p{a,b,c};
                do {values[index(p)]=value;} while (std::next_permutation(p.begin(),p.end()));
                ++evaluated;
            }
        }
        std::cerr<<"Grid first axis "<<a+7<<": "<<evaluated<<" sorted evaluations\n";
    }
    require(evaluated==14190,"Incomplete grid");
    for (int axis=0; axis<3; ++axis) invert_and_shift(values,axis,inverse);
    std::ifstream saved("reference.txt");
    require(saved.good(),"Cannot read saved tensor");
    std::size_t negatives=0, mismatches=0;
    for (std::size_t i=0; i<values.size(); ++i) {
        Integer expected;
        require(bool(saved>>expected),"Incomplete saved tensor");
        if (expected!=values[i]) {
            ++mismatches;
            if (mismatches<=10) std::cerr<<"Difference at flat index "<<i<<'\n';
        }
        negatives+=values[i]<0;
    }
    std::string extra;
    require(!(saved>>extra)&&saved.eof(),"Trailing saved tensor data");
    std::cout<<"{\"gridMinimum\":7,\"gridMaximum\":49,\"sortedEvaluations\":"<<evaluated
             <<",\"shiftedMinimum\":8,\"shiftedMaximum\":50,\"compared\":"<<values.size()
             <<",\"negative\":"<<negatives<<",\"mismatches\":"<<mismatches<<"}\n";
    require(mismatches==0&&negatives==79507,"Independent tensor comparison failed");
    positive_control(terms);
    held_controls(values,rows,terms,scale);
    std::cout<<"Held off-grid comparisons: 4. Positive Vandermonde control passed.\n";
}
