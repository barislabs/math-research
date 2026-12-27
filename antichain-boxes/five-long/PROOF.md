# Why two finite tables cover every b,c ≥ 5

Write $[m]=\{1,\ldots,m\}$ in its usual order. Let $e_k$ count
the size-$k$ antichains in $[5]\times[b]\times[c]$ and let
$A(z)=\sum_k e_k z^k$. We show that $A$ cannot have only real zeros.

## Counting the first fourteen coefficients

Call the coordinates colour, row and rank. Sort the points by increasing
row and within each row by increasing colour. A repeated colour within
a row would make two points comparable. Compress the rows and ranks
separately to consecutive integers in their original order. Write
$T_k(u,v)$ for the number of compressed types using $u$ rows and $v$
ranks. Choosing the two sets of actual coordinates gives

$$
e_k=\sum_{u,v} T_k(u,v)\binom{b}{u}\binom{c}{v}.
$$

Begin with one empty type. After each insertion keep the last colour,
$u,v$, and the minimum rank $q_i$ among earlier points of colour at
most $i$ for each of the five colours. Use $v+1$ for an empty minimum.
A new point of colour $i$ can start a new row or continue the current
row if its colour increases. It must lie strictly below every earlier
rank of colour at most $i$. This suffices because the order in a
shared row rules out reverse comparability.

A reused rank $r$ must satisfy $1\le r<q_i$. A fresh rank requires
$1\le r\le q_i$, since all old ranks at least $r$ move up by one.
For a fresh rank lift the affected minima as well, then take the
minimum with $r$ for each colour threshold at least $i$. The same
minimum update without lifting works for reuse. Removing the last
point and recompressing recovers the parent and both choices uniquely.
Thus the recurrence in [legacy.py](legacy.py) counts each type once.

## A sign that rules out real zeros

As $e_0=1$, write $A(z)=\prod_t(1+x_t z)$, counting multiplicities.
If every zero were real, all $x_t$ would be positive since $A$ has
nonnegative coefficients and no nonnegative zero. Newton's identities give

$$
s_k=\sum_t x_t^k=(-1)^{k-1}k e_k+
\sum_{j=1}^{k-1}(-1)^{j-1}e_j s_{k-j}.
$$

For either shift $\sigma=1,2$ the matrix with entries
$s_{\sigma+i+j}$ for $0\le i,j\le6$ would be positive semidefinite.
Indeed each $t$ contributes $x_t^\sigma w_t w_t^\top$ with
$w_t=(1,x_t,\ldots,x_t^6)^\top$. Hence its determinant would be
nonnegative.

Put $m=\sigma+12$. Multiply every entry by $(m!)^2/(bc)$ and call
the resulting determinant $D_\sigma(b,c)$. This preserves the sign.
For $k>0$, $e_k$ is divisible by $bc$ in the rational polynomial
ring and has degree at most $k$ in either variable. The same holds
for $s_k$ by the recurrence. The factorial scale clears denominators
for $k\le m$, since a product of factorials of indices summing to
$k$ divides $k!$ on each axis. After division by $bc$, entry $(i,j)$
has degree at most $\sigma+i+j-1$ on each axis. Summing along any
permutation gives a bound of $d=7(\sigma+5)$ per axis for $D_\sigma$.

[The generator](newton-five.py) evaluates $D_\sigma$ by exact elimination
on the square grid from 5 to $5+d$, using symmetry in $b,c$.
Taking successive forward differences on each axis gives exactly

$$
D_\sigma(b,c)=\sum_{i,j=0}^d
(\Delta_b^i\Delta_c^j D_\sigma)(5,5)
\binom{b-5}{i}\binom{c-5}{j}.
$$

This is ordinary Newton interpolation applied twice. The degree bound
ensures there is no remainder. [The table check](check-tables.py)
finds every coefficient strictly negative, 1,849 for $d=42$ and 2,500
for $d=49$. The binomial factors are nonnegative for integers $b,c\ge5$
and the constant basis term is 1. Thus both determinants are strictly
negative throughout the quadrant. This contradiction proves the claim.
The coefficients are real, so nonreal zeros occur in conjugate pairs.

## Cross-checks on the counts

An order ideal is determined by its antichain of maximal elements.
In successive rank layers write the row lengths for the five colours
as a weakly decreasing tuple $x$. The next tuple $y$ satisfies
$y\le x$ coordinatewise. A maximal element occurs at the end of row
$i$ precisely when $x_i>y_i$ and $x_i>x_{i+1}$, with zero padding
at the ends of the colour and layer ranges. Summing over such chains
checks degrees 0 through 14 for $(b,c)$ equal to $(3,3),(3,5),(4,4)$,
$(4,5),(5,5),(5,6)$.

The generator also counts types with all rows and ranks distinct
using just the minima. Write $M_k=T_k(k,k)$. As a control it checks
$2T_k(k-1,k)=kM_k-5kM_{k-1}$. In a distinct parent of size $k-1$,
choose one of $k$ row slots and a colour. Bound the new rank below
by the largest later rank of at least that colour, and above by the
smallest earlier rank of at most that colour. Use 0 and $k$ if
absent. The lower bound is strictly smaller by incomparability.
There is exactly one more fresh choice than reused choice because
a fresh rank can occupy the upper bound. Deleting a marked point
counts each distinct child $k$ times and each child with one tied
rank twice. Swapping the row and rank axes gives the stated identity.
