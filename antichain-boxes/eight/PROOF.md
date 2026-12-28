# Exact shift-one Hankel certificate

For a positive integer $a$, write $[a]=\{1,\ldots,a\}$ with its usual
order. The box uses coordinatewise order. Let $c_d$ count its $d$-element
antichains and set $F(z)=1+\sum_{d\ge1}c_dz^d$.

## Rank census

Compress the occupied coordinates independently to consecutive ranks starting
at 1. Write $N_d(u,v,w)$ for the number of compressed antichains that
use all three indicated rank sets. Compression and the choice of occupied
positions give
$$
c_d(a,b,c)=\sum_{u,v,w}N_d(u,v,w)\binom{a}{u}\binom{b}{v}\binom{c}{w}.
$$
The summation uses ordered triples. The stored keys are $(d,u,v,w)$ with
$u\le v\le w$, and the verifier inserts each distinct permutation once.
A coordinate binomial is zero when its lower index exceeds the box side.
Degree zero has the sole key $(0,0,0,0)$ and count one. The degree-13
slices fix the smallest occupied count, separately for 1 through 11 and
jointly for 12 and 13. Each positive key belongs to exactly one slice.

## Rank-state recurrence

List an antichain in increasing second rank, using increasing first rank
within ties. Two points cannot share both first and second coordinates.
For a partial list, let $a_0,b_0,c_0$ be the occupied rank counts and let
$q_i$ be the least third rank among preceding points whose first rank
is at most $i$. Use $c_0+1$ for the empty prefix. The vector is weakly
decreasing. With zero-based first-rank indices, $q_i\le d-i$
after $d$ points because the prefix uses at least $i+1$ points and
every rank below $q_i$ lies outside it.

To insert a point, choose an existing first label or a gap for a new one.
Let $q$ be the bound for its preceding first labels including equality
for an existing label. For a new label use the preceding prefix bound.
The second label can be new, or can reuse the last row if the chosen first
label lies strictly after that row's last first label. A reused third
rank is in $1,\ldots,q-1$. A fresh third rank can be inserted in any of
the $q$ gaps of indices $1,\ldots,q$. These conditions are exactly
incomparability with preceding points. Every earlier second label is
at most the new one, and a point in the current row has first label
strictly less than the proposed one. The remaining third-rank comparison
therefore excludes precisely the ranks at or above the prefix minimum.

For a fresh third rank at $r$, increase older ranks at or above $r$ by one.
For first labels at or beyond the new point, update the prefix minimum to
$min(r,q_i)$, using the old indices before the first-label insertion.
Insert a new $q_i=r$ when a first label is created. The inverse step deletes
the last point in the specified order and compresses ranks again. This gives
a bijection between legal transitions and compressed antichains.

The counter groups states by $(a_0,c_0,q)$, with sparse weights indexed
by $b_0$ and the last first label. A new row sums all last-label weights.
A reused row sums only weights whose last label is strictly smaller than
the proposed first label. Pruning discards a state only when the target
rank slice cannot be reached with at most one new rank on each axis per
remaining insertion.

The final two insertions are summed without storing the last two maps.
Let $t,z\in\{0,1\}$ be the flags for fresh third ranks in the two
insertions and let $n=q-1+t$ be the first insertion's number of choices.
For the second insertion, its effective prefix bound for each first
insertion rank $r=1,\ldots,n$ is one of $c_0+t+1$ for an empty prefix,
$Q+t$ for a prefix strictly preceding the first insertion, $r$ at the
first insertion, or $min(r,Q)$ for a later prefix. Here $Q$ uses the
old first-label index. Summing each bound minus $1-z$ gives, respectively,
$$
n(c_0+t+z),\quad n(Q+t-1+z),\quad T(n)-n(1-z),\quad
T(n)-T(\max(n-Q,0))-n(1-z),
\qquad T(k)=k(k+1)/2 .
$$
The last case subtracts the part of the sum in excess of $Q$.
The same strict first-label order governs reuse of the second rank in
both insertions. Because the output is restricted to sorted rank triples,
the counter does not divide by a permutation factor. Arithmetic overflow
is a hard error.

## Real roots imply a nonnegative determinant

Put $s_d=(-1)^{d-1}d[z^d]\log F(z)$. If all roots of $F$ are real,
they are strictly negative since the coefficients are nonnegative and the
constant is one. Writing $F(z)=\prod_j(1+\lambda_j z)$ then gives
$\lambda_j>0$ and $s_d=\sum_j\lambda_j^d$. Consequently
$$
H=(s_{1+i+j})_{0\le i,j<7}
 =\sum_j\lambda_j(1,\lambda_j,\ldots,\lambda_j^6)^\top
                         (1,\lambda_j,\ldots,\lambda_j^6)
$$
is positive semidefinite, so its determinant is nonnegative. Only
$c_1,\ldots,c_{13}$ enter the test. Since $F$ has real coefficients, a
negative determinant proves the presence of a nonreal conjugate pair.

## Integer scaling and degree bound

Every positive-degree $c_d$ contains a factor $abc$ as a polynomial in
the side lengths, and has degree at most $d$ in each side. Each logarithm
term contributing to $s_d$ is a product of coefficients whose indices
sum to $d$. Their grouped weights are integers. For multiplicities
$m_j$ with $\ell=\sum_j m_j$ and $d=\sum_j jm_j$, the absolute
weight $d(\ell-1)!/\prod_j m_j!$ is a sum over $m_j>0$ of $j$ times
the multinomial coefficient with $m_j$ decreased by one.
For each side the product of the factorial denominators of
its binomial factors divides $d!$, hence divides $13!$. Thus
$(13!)^3s_d/(abc)$ is a polynomial with integer coefficients of degree
at most $d-1$ in each side. In every term of the order-seven
determinant, the sum of the unscaled moment indices is
$7+2(0+1+\cdots+6)=49$. Hence the determinant of the scaled moments
has degree at most $49-7=42$ in each side. Its value is
$$
D(a,b,c)=\frac{(13!)^{21}}{(abc)^7}\det H
$$
on positive boxes. The scalar preserves sign.

## Exact conversion and independent checks

The order of saved entries is lexicographic in $(i,j,k)$, each between
0 and 42 inclusive. Using zero-based indexing, the flat index is
$(43i+j)43+k$. The primary verifier evaluates $D$ on the tensor grid
$8,\ldots,50$, using Newton's identities and fraction-free Bareiss
elimination, then computes forward differences along each axis.
Symmetry reduces each grid check to its 14,190 sorted triples.

The independent verifier evaluates the grid $7,\ldots,49$.
For each partition $d=\sum_j j m_j$ with $\ell=\sum_j m_j$, it adds
$$
(-1)^{d+\ell}\frac{d(\ell-1)!}{\prod_jm_j!}\prod_j c_j^{m_j}
$$
to $s_d$. This is the formal log expansion with equal terms grouped.
It builds the determinant by appending one column to a signed subset
at each row, with the sign given by the number of preceding columns
larger than that column. It inverts the binomial evaluation matrix
using coefficients $(-1)^{i-j}\binom{i}{j}$ and shifts the anchor from
7 to 8 on each axis by Pascal's identity, sending $u_i$ to
$u_i+u_{i+1}$ with $u_{43}=0$.

Both methods compare all 79,507 integers with the saved coefficient
tensor. As extra checks, direct evaluation and reconstruction must agree
at four held boxes outside both grids. The control polynomial
$\prod_{j=1}^7(1+jz)$ has roots $-1/j$ and positive parameters
$\lambda_j=j$. Its positive weighted squared Vandermonde determinant
checks the sign convention.

Every saved coefficient of $D$ in the basis
$\binom{a-8}{i}\binom{b-8}{j}\binom{c-8}{k}$ is strictly negative.
All basis values are nonnegative for the integer boxes in the theorem and
the constant basis term is one. Thus $D$ is strictly negative on this
entire range.

Fast mode checks the count witnesses against saved projections
and small order-ideal computations. Full mode regenerates every slice
from the counting rules. Both modes run the same
exact determinant and interpolation checks.
