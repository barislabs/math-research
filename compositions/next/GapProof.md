# Vatter's conjecture for two families of hosts with parts 1 and M

Fix an integer $M\ge2$. Let $F_w(x)$ count distinct generalised subwords of $w$ by the sum of their
parts. The following two families satisfy Vatter's rank-unimodality conjecture.

1. For a host with parts in $\{1,M\}$ and at least one $M$, let $g$ be the
   length of a run of ones, including a run at either end. Delete that gap
   from the gap list. If the remaining gaps have lengths $g_i$ and
   $g+1\ge\sum_i(M+g_i-\min(2,g_i+1))$, then $F_w$ is unimodal.
2. For $M=2$, ignore gaps of length at most two. If the other gaps can be
   grouped into blocks of four to seven, each of spread at most four, with
   up to three ungrouped gaps, then $F_w$ is unimodal. In particular this
   covers any host with at most three long gaps, and any host where each
   long gap length occurs at least four times.

The gap is the whole run of ones between consecutive copies of $M$ or at an
end. A gap can have length zero. The spread of a block is its largest length
minus its smallest. The second assertion uses an exact finite certificate
for polynomial inequalities, detailed below.

## Reversing the gap product

Write $[t]=1+x+\cdots+x^{t-1}$, $S_M=x+\cdots+x^M$, and
$R=[M]-x^M$. For a host of weight $N$ define $Q=x^N F_w(1/x)$.
The largest-part identity from [Short-v2.md](../Short-v2.md) makes
$1+(S_M-1)F_w$ a product of the factors $1+(S_M-1)[g_i+1]$.
Reverse each factor about degree $M+g_i$. Its reversal is

$$
H_{g_i}=[M-1][g_i+1]+x^{M-1}=R[g_i+1]+x^{M+g_i}.
$$

Thus with $P=\prod_i H_{g_i}$, we have $RQ=P-x^{N+M}$. Inserting a gap $g$
adds one copy of $M$ and changes the reversal to
$Q'=H_gQ+x^{N+M}[g+1]$. Since $(1-x)H_g=R-x^{g+1}[M-1]$, it follows that

$$
(1-x)Q'=P-x^{g+1}[M-1]Q-x^{N+M+g+1}. \tag{1}
$$

The first term has nonnegative coefficients and degree
$\sum_i(M+g_i-\min(2,g_i+1))$. The other terms are subtracted and start at
or after degree $g+1$. If $g+1$ reaches the degree of $P$, the supports of
the positive and negative terms overlap in at most one position. The
first differences of $Q'$ cannot become positive after becoming negative.
This proves part 1.

## The binary induction

For $M=2$ we have $R=1+x-x^2$, $[M-1]=1$, and $H_g=[g+1]+x$. Suppose
$Q$ and $P$ are unimodal and $m$ is a mode of $Q$. In the actual rank range
of $Q'$, the new first difference at $n$ is $p_n-q_{n-g-1}$ by (1).

For $n\le m$, this is nonnegative because
$p_n=q_n+q_{n-1}-q_{n-2}$ and $q_n\ge q_{n-g-1}$. For $n\ge m+2$ one has
$p_n\le q_n\le q_m\le p_m$. This applies within the old rank range by
monotonicity of the tail of $Q$. Beyond that range the same inequality
follows by zero padding and the cancellation of the terminal monomial.
Since $P$ is unimodal, it follows that $p_n$ is nonincreasing from $m+1$.
While $n-g-1\le m$, the subtracted term is nondecreasing. After it passes
$m$, we have $n\ge m+2$ and $p_n\le q_n\le q_{n-g-1}$. Thus the differences
cannot recover after a strict fall, and $Q'$ is unimodal.

Start with a single gap, whose rank polynomial is an interval. Products
of gap factors are commutative, so gaps can be appended in a convenient
order. We need the following facts.

- The small factors $H_0,H_1,H_2$ are log-concave.
- For $3\le g\le h$, $H_gH_h$ is unimodal. Its first differences are the
  coefficients of $(R-x^{g+1})H_h$. The coefficients of $RH_h$ are
  $1,3,2,0$, followed by ones through degree $h$, then $0,-1$.
  At degrees below $g+1$ they are nonnegative. From $g+1$ onward they
  are at most one and the shifted subtraction is at least one whenever
  needed.
- Three factors of spread at most four have a unimodal product, as shown
  below. Four to seven such factors have a log-concave product by the certificate.

A log-concave sequence with interval support preserves unimodality by
convolution, and two such sequences have a log-concave convolution.
Append all small gaps first. Complete each block of four to seven
before starting the next. At each stage the product of completed blocks
and small factors is log-concave. The current block prefix is unimodal
by the preceding facts. Append the ungrouped gaps last. At most two of
them are present before the last append, so the binary induction applies
through the final step. [Vatter, Proposition 2.3](https://dmtcs.episciences.org/en/articles/17543/download)

## Three nearby factors

Let the three lengths be $g+e_i$ with $0\le e_i\le4$, $\min e_i=0$, and put
$s=\sum e_i$, $G_i=g+e_i+1$. Write $D_t(n)=[x^n]R^t/(1-x)^2$,
zero for $n<0$. The coefficient of $(1-x)\prod_i H_{g+e_i}$ at $n\le 3g+s$ is

$$
D_3(n)-\sum_iD_2(n-G_i)+\sum_{i<j}D_1(n-G_i-G_j).
$$

The initial values of $D_3$ are $1,5,9,8,7$, then $n+4$ for $n\ge5$.
For $D_2$ they are $1,4,6$, then $n+3$ for $n\ge3$. For $D_1$
they are 1 at zero and $n+2$ for $n\ge1$.

Assume $g\ge22$. For $n<g+1$ the difference is positive. For
$g+1\le n\le g+7$, the three subtractions total at most 27 and
$D_3(n)\ge g+5$. For $g+8\le n<2g+2$ the difference is
$3g+s-2n-2$, which decreases with $n$. Finally put $h=n-2g-2\ge0$.
For $h\le8$ the pair terms total at most $3(h+2)$, so the difference
is at most $-g+s+h<0$. For $h\ge9$ it is exactly $-g-s+h$,
which is at most $-2$ while $n\le3g+s$. The cases $3\le g<22$ are
checked by direct convolution in the accompanying verifier.

## The log-concavity certificate

For a fixed $k$ between four and seven, take offsets
$0=e_1\le\cdots\le e_k\le4$. Set $G=g+1$ and
$L=\max(2k,k\max e_i)+1$. The product is

$$
\prod_{i=1}^{k}H_{g+e_i}
=\frac{\prod_i(R-x^{G+e_i})}{(1-x)^k}.
$$

A subset of $j$ factors contributes a shift by $jG+\sum e_i$ over that
subset, multiplied by $(-1)^jR^{k-j}/(1-x)^k$. Each coefficient is
therefore an exact sum of binomial coefficients. We check the finitely
many cases $3\le g\le L$ directly. For larger $g$ write the tested
rank as $n=qG+c$, $0\le c\le g$. Up to degree of the product it suffices
to take $0\le q\le k$. The verifier divides the remainder into the fixed
values $0\le c\le L$, the interior $L+1\le c<g$, and $c=g$.

For each of those ranges, each term in the three coefficients
$p_{n-1},p_n,p_{n+1}$ either vanishes throughout or is a polynomial
of degree at most $k-1$ in the affine parameters for the range.
Indeed, a term from a subset of size $j$ can have a further shift
of at most $j\max e_i+2(k-j)<L$. Thus smaller quotients fully contribute,
larger quotients give zero, and the same-quotient shifts are decided
by the fixed value of $c$ or by the specified range. At $c=g$ the
next quotient contributes to $p_{n+1}$ only through zero additional
shift. Consequently each determinant $p_n^2-p_{n-1}p_{n+1}$ is a
polynomial of degree at most $2k-2$ on the range.

The verifier writes the free parameters as nonnegative integers
using affine substitutions. It evaluates the determinant on the grid
$0\le u,v\le 2k-2$. Iterated forward differences at zero give its
coefficients in the basis $\binom ui\binom vj$. Verifying all these
coefficients are nonnegative proves the inequality on the entire
range, since every basis element is nonnegative at nonnegative
integer parameters. The checks cover all 441 offset patterns.
The determinant computation uses exact integer arithmetic.

    python -B verify_gap_proof.py

These statements do not resolve the unrestricted conjecture.
[Vatter, Conjecture 2.6](https://dmtcs.episciences.org/en/articles/17543/download),
[Zhang–Zhang](https://arxiv.org/abs/2611.28619),
[Yonezu's alternating case](https://doi.org/10.5281/zenodo.23954555)
