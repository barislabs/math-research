# Fixed side seven by the shift-one test

For fixed side 7, the antichain count is
$c_k(7,b,c)=\sum_{u,v}N_{k,u,v}\binom bu\binom cv$.
The rank state stores the occupied ranks $u,v$, last fixed-axis
label, and the seven nonincreasing rank bounds $q_i$. Use the
[rank recurrence](../six-and-tail/PROOF.md) with seven labels. Order
the points by their $b$ coordinate, breaking ties by increasing label.
Here $q_i$ is the smallest $c$ rank among earlier labels at most $i$,
or $v+1$ when there is none. The totals $N_{k,u,v}$ count compressed
antichains using all $u$ and $v$ ranks. At degree $k\ge1$ the
$7^k$ label choices, two sets of cuts between adjacent ranks and
at most $k!$ permutations bound the total by $7^k4^{k-1}k!$.
This fits in 128 bits through degree 13.

From a state at degree 11, choose the first label $i$ and fresh
rank flag $t$. There are $n=q_i-1+t$ allowed ranks $r$. For the
second label $j$ and fresh rank flag $z$, if $j<i$ the updated
bound is $q_j+t$ for every allowed $r$, since $r\le q_i\le q_j$.
If $j\ge i$ it is $\min(r,q_j)$. The respective pair counts are

$$
n(q_j+t-1+z), \qquad T(n)-T(\max(n-q_j,0))-n(1-z),
\qquad T(n)=n(n+1)/2.
$$

The first point may reuse the current first-axis rank when one
exists and $i$ exceeds the last label. The second may reuse it
when $j>i$. These counts give degrees 12 and 13 directly from
the degree-11 map.

Let $s_k=(-1)^{k-1}k[z^k]\log(1+\sum_{k\ge1}c_kz^k)$.
If the antichain polynomial were real-rooted, all its roots
would be strictly negative, and $(s_{1+i+j})_{0\le i,j<7}$
would be a sum of positive semidefinite rank-one matrices.
Each moment has a factor $bc$ and degree at most its index in
each side. The determinant of the moments scaled by $(13!)^2/(bc)$
therefore has degree at most 42 in each variable. The degree
bound follows by adding the moment indices in any determinant
term and subtracting seven for the common factor in each
variable. All 1,849 Newton coefficients in the basis
$\binom{b-7}{i}\binom{c-7}{j}$ are strictly negative. Every
basis function is nonnegative for integers $b,c\ge7$, and the
constant basis function is one. The determinant is strictly
negative on that quadrant, proving non-real-rootedness there.

The saved degree-0 through degree-12 totals matched byte for
byte. The two streamed implementations agreed through degree 9.
The checker also compared initial rank counts with independent
compression, compared seven order-ideal slices, and verified 840
rank-pair multiplicities by direct summation.
