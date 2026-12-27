# Proof

## The Hankel sign test

Let $f(z)=1+\sum_{k\ge1}c_kz^k$ have nonnegative coefficients. If all its
zeros are real, each is strictly negative. Write
$f(z)=\prod_j(1+\lambda_jz)$ with $\lambda_j>0$. Its Newton sums are
$s_k=(-1)^{k-1}k[z^k]\log f(z)=\sum_j\lambda_j^k$. The order-seven
matrix $(s_{\sigma+i+j})_{0\le i,j<7}$ is positive semidefinite since it
is a sum of rank-one matrices weighted by $\lambda_j^\sigma$.
A negative determinant rules out real-rootedness. A common positive
multiplier on the moments and a positive geometric scaling
$s_k\mapsto c^k s_k$ preserve the sign. The geometric scaling amounts
to a positive diagonal congruence and a common scalar. Only moments
through degree 14 are used.

## Exact rank counts and side six

Fix the first side at six. Sort points by their rank on the $b$ axis,
breaking ties by increasing fixed label. Points with the same $b$ rank
have different fixed labels. Let $u,v$ count occupied ranks on the two
growing axes. For each fixed label $i$, store the least occupied $c$
rank $q_i$ among preceding points with label at most $i$, with $v+1$
as the empty sentinel. Store the last fixed label.

The next point may start a new $b$ rank, or reuse the current rank if
its label exceeds the last one. A new $c$ rank can be inserted at
$r\le q_i$, and a reused rank must satisfy $r<q_i$. These inequalities
exclude every comparable earlier point. Inserting a new rank increases
each old rank at or above it. Below the new label this gives the new
stored minimum. At or above the new label the new point also lowers
the minimum to at most $r$. Deleting the last point and closing empty
ranks recovers its parent.

The type totals $N_{k,u,v}$ give $c_k(6,b,c)=\sum_{u,v}N_{k,u,v}\binom bu\binom cv$.
Each nonconstant coefficient has a factor $bc$ over the rationals and
degree at most $k$ in each growing variable. The Newton recurrence
preserves these bounds. Scale each moment by $(\sigma+12)!^2/(bc)$.
The factorials clear the binomial denominators, and the determinant
degree in each variable is at most $7(\sigma+5)$. The bivariate forward
differences at $(6,6)$ reconstruct each determinant in the basis
$\binom{b-6}{i}\binom{c-6}{j}$. All 1,849 shift-one entries and all
2,500 shift-two entries are strictly negative. The basis takes
nonnegative values on the integer quadrant and has constant term
one, so the determinant is strictly negative there.

For the limiting count, use distinct ranks on both growing axes and
compress the fixed labels to their used ranks. A fresh label occupies
an ordered slot between used labels or at an end. The allowed ranks
on the second growing axis are bounded by the preceding minimum,
using the empty sentinel for the lowest fresh label. The same
minimum update applies. Deleting the last point and any now-unused
label recovers the unique parent. The totals $G_{k,r}$ give
$M_k(a)=\sum_rG_{k,r}\binom ar$ and $L_k(a)=M_k(a)/(a^k(k!)^2)$.

Through degree 14 the fixed-six total is bounded by $6^k k!4^{k-1}$.
The possibilities are a list of fixed labels, a composition of the
sorted $b$ ranks, and a weak order on the $c$ axis encoded by a
permutation and ties. The limiting counter has at most $(k!)^2 2^{k-1}$
types, from the second growing-axis permutation and the weak order
on fixed labels. Even with a factor of 14 for a multiplied transition,
the respective maximum bounds are
$6418503470747518541401109299200$ and $871635045513035482398720000$,
strictly below $2^{128}$. State totals and transition counts are
nonnegative subcounts. The fixed-six state keys use at most 35 bits
and the limiting keys use at most 56 bits. Every stored rank or
sentinel fits in four bits. The programs also check addition and
packed rank ranges.

A separate Python rank compression checks the smaller fixed-six
census. A direct order-ideal recurrence counted by maximal elements
checks the first 15 coefficients at $(6,6,6)$ and six smaller
slices. An uncompressed minimum recurrence independently checks
the limiting slices at $a=5,6$ through degree 14.

## Limiting determinant and uniform margin

Use the raw coefficients $M_k(a)/(k!)^2$ and scale each Newton moment
by $(\sigma+12)!^3/a$. Each nonconstant coefficient is divisible by
$a$ over the rationals. The Newton recurrence preserves this and the
factorial cubed clears the binomial and rank denominators. The
determinant polynomial has degree at most $7(\sigma+5)$. All 43
shift-one and all 50 shift-two forward differences at $a=5$ are
strictly negative. If $p(a)$ is the shift-two polynomial, the
limiting determinant for the normalized coefficients $L_k(a)$ is
$p(a)/((14!)^{21}a^{49})$.

For $5\le a<512$ compute the exact minimum magnitude of those
normalized determinants. For $a\ge512$ keep the leading negative
forward difference. Its normalized magnitude has a fixed positive
lower bound since $\binom{a-5}{49}/a^{49}$ is the increasing product
$\prod_{j=5}^{53}(1-j/a)/49!$. The minimum of the two bounds is a
uniform rational margin $\eta>0$.

## Finite moments to second order

Set $F_k=c_k(a,b,c)/(abc)^k$, $S=1/b+1/c$, $C_k=\binom{k}{2}$, and
$E_k=G_{k,k}/(k!)^3$. The probabilities that $k$ independent points
are pairwise incomparable are respectively $k!F_k$, $k!L_k$, and
$k!E_k$ for the discrete box, the two continuous growing axes and
all axes continuous. Rounding adds comparabilities. The event of
tied bins is independent of the continuous label permutation on
each axis. Thus $|F_k-L_k|\le C_k E_kS$ and $F_k\le E_k$.

Let $T_k$ count types with exactly one doubled $b$ rank and distinct
$c$ ranks. Among the $(k-1)M_k$ merges of adjacent distinct $b$
ranks, each legal merge has two preimages. An illegal merge is an
adjacent decreasing pair in the fixed-label and $c$-rank order.
The number of such marked pairs is $akM_{k-1}-M_k$. Start with a
$(k-1)$-type, choose a fixed label and one of the $k$ insertion ranks
on the $c$ axis, then put the new point immediately after its last
two-coordinate dominator, or first if none exists. Every old point
dominated by the new point lies after all its dominators, by
antichainhood, so this insertion is legal. If the point is first,
each type occurs once. Otherwise the new point marks the second of
an adjacent decreasing pair, and deletion and reinsertion give
the inverse. Therefore $2T_k=kM_k-akM_{k-1}$. Axis symmetry gives
the same count for a tie on the other axis.

For $b,c\ge k$, put $Q_j(b)=\prod_{h=0}^{j-1}(1-h/b)$. The no-tie
contribution is $L_kQ_k(b)Q_k(c)$. The exactly-one-tie contribution
on the $b$ axis is $kT_k Q_{k-1}(b)Q_k(c)/(ba^k(k!)^2)$, with a
symmetric term for $c$. The linear coefficient of $S$ is
$(kL_k-L_{k-1})/2$.

The no-tie term exceeds its linear truncation by at most
$C_k^2 E_kS^2/2$ by the first two inclusion–exclusion bounds. The
one-tie terms fall short of their linear truncation by at most
$C_k^2 E_kS^2$, using $kT_k/(a^k(k!)^2)\le C_kL_k$ and the union
bound for the products of $Q_j$. The at-least-two-tie contribution
is between zero and $C_k^2 E_kS^2/2$. It is bounded by the sum over
pairs of distinct pair-tie events. Those joint probabilities are
$b^{-2}$, $c^{-2}$ or $(bc)^{-1}$, even when two same-axis events
share a label. The event of at least two pair-ties is independent
of the rank permutations. The signs of these three errors give
an absolute coefficient remainder at most $C_k^2 E_kS^2$.

For $L(z)=\sum L_kz^k$, the first variation of the logarithm is
$S z(L'/L-1)/2$. Hence the linear Newton perturbation is $k s_k S/2$
for $k\ge2$ and zero for $k=1$. In the shift-two determinant the
indices sum to 56 in every product, giving first variation $28S$
times the limiting determinant.

Writing $t=1/a$, the identity
$\binom ar/a^k=t^{k-r}\prod_{j=0}^{r-1}(1-jt)/r!$ makes the
limiting moments exact polynomials in $t$. Bernstein coefficients
on 16 subintervals of $[0,1/5]$ bound their absolute values by $M_k^*$.
Set $D_k=C_kE_k$, $U_k=C_k^2E_k$, and $L_k^*=kM_k^*/2$ for $k\ge2$,
zero otherwise. A bound for the quadratic Newton remainder is

$$
R_k=kU_k+\sum_{j=1}^{k-1}
\bigl(E_jR_{k-j}+U_jM_{k-j}^*+D_jL_{k-j}^*\bigr).
$$

In each recurrence product, multiply the moment remainder by the
actual coefficient, the coefficient remainder by the limiting
moment, and the coefficient difference by the linear moment term.
These give the three terms in the sum. The verifier regenerates
both preceding rational remainder bounds as controls.

## Diagonal scaling and the adjugate

Let $A_{ij}=s_{i+j+2}(a)$ for $0\le i,j<7$ and let $H$ be the finite
shift-two Hankel matrix. Set $D_{ii}=1+(i+1)S/2$. Comparing $H$ with
$DAD$ cancels the first variation. It gives $D^{-1}HD^{-1}=A+B$
with $|B_{ij}|\le S^2P_{ij}$, where
$P_{ij}=R_m+(i+1)(j+1)M_m^*/4$ and $m=i+j+2$. Division by
$D_{ii}D_{jj}$ cannot enlarge that bound.

The cofactor deleting row $i$ and column $j$ has degree at most
$48-i-j$ in $t$, since its terms use six moment polynomials
of degree at most their index minus one. Bareiss elimination
after clearing denominators gives sampled cofactors for exact
interpolation. Three independent rational points test these
polynomials, along with extra grid points for the lower degrees.
Exact Bernstein coefficients on 32 subintervals of $[0,1/5]$
bound the absolute adjugate by a matrix $C$ entry by entry.

Hence $|A^{-1}B|\le S^2 CP/\eta$. For positive weights $w_i$, use
the sup norm of each coordinate divided by its weight. The
maximum weighted row sum of $CP$ bounds the induced matrix norm.
The checker verifies $S^2\|CP\|_w<\eta$ for
$S\le 2/3{,}145{,}975{,}089{,}910$ and checks that the same norm
inequality fails at the preceding integer threshold.

For $0\le u\le1$ the norm of $uA^{-1}B$ is below one, so
$I+uA^{-1}B$ is invertible by the geometric series. The
determinant of $A+uB$ stays negative by continuity. The positive
diagonal congruence preserves its sign when restoring the
finite matrix. This proves the uniform tail.
