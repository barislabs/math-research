# Nonreal zeros for a family of four-chain products

Write $[m]=\{1,\ldots,m\}$ with its usual order.
Let $P_{b,c}(t)$ enumerate antichains by size in the componentwise
product $[2]\times[2]\times[b]\times[c]$. For integers $2\le b\le c$,
$P_{b,c}$ has a nonreal root. The proof combines exact finite
censuses with Newton coefficient certificates on infinite parameter
regions.

Run from this directory with Python 3.9 or later and g++ with C++17
and unsigned 128-bit integer support.

Tested with Python 3.12.14. The first command uses GNU coreutils.

    sha256sum --strict -c SOURCE.SHA256SUMS
    python3 -B check.py

The checker compiles the census in a temporary directory. It uses only
the Python standard library, the C++ standard library, and GCC's
unsigned 128-bit integer type. Every certificate uses exact integer
arithmetic. The checker prints the verified regions and fails with a
nonzero exit on an invalid census or certificate. It requires Python
assertions to be enabled. The source directory remains free of
generated files.

## Counting the coefficients

In a fixed $2\times2$ slice, an order ideal is a monotone height
array $h$. Consecutive slices have arrays $h,k$ with $k\le h$
coordinatewise. Let $E(h)$ be the positive entries whose height
strictly exceeds the height of every immediate successor within
the slice. The corresponding top elements are maximal in the whole
ideal exactly at entries $i\in E(h)$ with $k_i<h_i$. The last
slice uses $k=0$. Counting maximal elements counts antichains
because each antichain is the set of maximal elements of a unique ideal.

The transition weight is

$$
t^{|\{i\in E(h):\,k_i<h_i\}|}
 =\prod_{i\in E(h)}(1+(t-1)[k_i<h_i]).
$$

Expanding the product expresses each update using rectangular
prefix sums. Exact truncation at degree 17 retains every coefficient
used below. Arithmetic is modulo $2^{128}$, and every output
coefficient is at most $\binom{4\cdot17^2}{17}<2^{128}$, so its
nonnegative representative is the exact count.

The full degree is $4b-\max(0,2-(c-b))$ for $1\le b\le c$.
To see this, take symmetric chain decompositions, starting with
chains. A product of two chains decomposes by peeling the bottom
row and rightmost column as one symmetric chain and repeating on
the remaining rectangle. Taking products of the chains in
decompositions extends the construction to four axes. Each chain
meets a middle rank, so the width is the size of that rank.
Reading the middle coefficient of
$(1+t)^2(1+\cdots+t^{b-1})(1+\cdots+t^{c-1})$ gives the formula.
A zero-length axis gives the empty poset and degree zero. The
checker requires exactly the census pairs $0\le b\le c\le17$ and
checks both the degree bounds and independent small enumerations.

For size $k$, compress the occupied levels on the $b,c$ axes.
Comparability is unchanged. Writing $C_{ijk}$ for the counts
using all $i$ and $j$ levels gives

$$
a_k(b,c)=\sum_{i,j=0}^{k} C_{ijk}\binom bi\binom cj .
$$

Two finite binomial inversions of the census compute $C_{ijk}$.
The checker verifies their nonnegativity and reconstructs the
census through degree 15. The formula bounds the degree of $a_k$ in each axis by
$k$ and its total degree by $2k$.

## The Hankel obstruction

Let $s_j$ be the power sums of the negative reciprocals of the
roots of $P_{b,c}$. The constant coefficient of $P_{b,c}$ is
one, so the reciprocal monic polynomial has descending
coefficients $(-1)^ka_k$. Newton's identities give $s_j$ from
these coefficients. The zeroth sum $s_0$ is the full degree.
If every root of $P_{b,c}$ were real, its positive coefficients
would force all roots to be negative. The negative reciprocals
would then be positive. Both the unshifted Hankel matrix
$(s_{i+j})$ and shifted matrix $(s_{i+j+1})$ would be positive
semidefinite. Their quadratic forms are sums of squares, with
weights one and the negative reciprocals, respectively. A negative
principal determinant gives the desired obstruction.

Each product in an order-$r$ determinant with shift $h$ has
Newton weight $\sum_{i=0}^{r-1}(i+\sigma(i)+h)=r(r-1+h)$. For
$j>0$, Newton's identities give $s_j$ degree at most $j$
per axis and total degree at most $2j$. The unshifted infinite
row $b=2,c\ge4$ has constant degree eight, so $s_0=8$ there.
All other infinite regions use the shifted matrix. These facts give
the following bounds.

| Region | Minor | Degree bound |
|---|---|---|
| $b=2,\ c=4+x$ | Unshifted order 7 | $42$ in $x$ |
| $b=4+x,\ c=b+d,\ d=0,1$ | Shifted order 8 | $128$ in $x$ |
| $3\le b\le9,\ c=b+2+x$ | Shifted order 7 for $b=3$, order 8 otherwise | $r^2$ in $x$ |
| $b=10+x,\ c=b+2+y$ | Shifted order 8 | Total degree $128$, $y$-degree $64$ |

The four points $(2,2),(2,3),(3,3),(3,4)$ are checked directly.
Together with the table, they cover every allowed pair.

## Newton differences

For each region, evaluate the determinant at integer nodes using
the compressed counts, Newton sums, and pivoted fraction-free
Bareiss elimination. For a univariate degree bound $m$, the nodes
are $0,\ldots,m$. For the last region the 6,305 nodes are
$x,y\ge0,\ x+y\le128,\ y\le64$. This lower set contains the
support of the Newton expansion by the degree bounds above.

In that expansion the coefficient of
$\binom{x}{i}\binom{y}{j}$ is $\Delta_x^i\Delta_y^jD(0,0)$.
The two successive difference tables use only nodes inside the
lower set. The checker verifies that the constant is strictly
negative and every other coefficient is nonpositive. Binomial
basis terms are nonnegative at nonnegative integer arguments, so
the determinant is negative throughout the region. This is a
computation-assisted proof for the stated four-chain family.

## Related reading and credits

For related results see [Jiang](https://arxiv.org/abs/2609.10609),
[Chen, Dong and Tang](https://arxiv.org/abs/2609.28983), and
[Ding and Dong](https://arxiv.org/abs/1905.06692).

Research direction by Baris Ari · BarisLabs. Codex GPT-6.2 Sol
developed the census and Hankel certificates. Codex GPT-6.3 Astra
reviewed the approach and suggested the 6,305-node lower set.
The Codex coordinator proposed using forward differences on those nodes.
This is an AI-reviewed computer-assisted proof. It has no Lean or human review.

Original software follows the project's [Apache-2.0 licence](../../LICENSE).
Original text is licensed under [CC BY 4.0](../../CREDITS.md#licences).
