# Nonreal zeros of the antichain polynomial of large boxes

Let $A_{a,b,c}(z)=\sum_k A_k z^k$, where $A_k$ counts the $k$-element antichains of the product of chains $[a]\times[b]\times[c]$. If $a,b,c\ge 23{,}284{,}542$, then $A_{a,b,c}$ has a nonreal zero.

## Rank counts

Put $e_k=A_k/(abc)^k$, $S=1/a+1/b+1/c$, and $C_k=\binom{k}{2}$. For $0\le k\le14$, let $M_k$ count the antichains of rank triples in which all three axes have $k$ distinct ranks. The first-coordinate ranks are sorted, so each object is a pair of permutations. Let $T_k$ count the rank antichains with exactly one tied pair in the second coordinate and no ties in the other two. Labels are consecutive ranks in both counts. By axis symmetry the same $T_k$ applies to a tie in either other coordinate. Define

$$
L_k=\frac{M_k}{(k!)^3},\qquad U_k=\frac{T_k}{(k-1)!(k!)^2},\qquad D_k=C_k L_k-U_k.
$$

Take $U_k=0$ for $k=0,1$. Process first-coordinate ranks in increasing order. After $m$ points, let $q_i$ be the smallest third-coordinate rank among points with second rank at most $i$. Insert a new third-coordinate rank $r\in[1,m+1]$. A fresh second rank after position $i$ is legal exactly when $r\le q_i$, with $q_0=m+1$. Reusing rank $i>0$ is legal by the same test and consumes the sole tie. The test includes equality in the second coordinate because weak coordinate inequalities define the product order. Update the old third-coordinate ranks at or above $r$ by adding one. Below the new second rank, the updated minimum is the lifted old minimum. At and above the new second rank, take the minimum with $r$. These updates require only the vector of minima. Deleting the last point recovers its parent, with both axes compressed back to consecutive ranks. Thus the recurrence counts each rank object exactly once.

For an independent check on $M_k$, write the two untied rank permutations as $\pi,\sigma$. Antichainhood is equivalent to $\operatorname{Inv}(k+1-\pi)\subseteq\operatorname{Inv}(\sigma)$, where an inversion is a pair of positions $i<j$ in decreasing value order. The checker enumerates those pairs of inversion sets through $k=7$, brute-forces the one-tie rank arrays through $k=5$, and matches $M_0,\ldots,M_{14}$ against [the table of weak-order intervals](https://oeis.org/A007767).

## Coefficient estimates that keep the first variation signed

Consider $k$ independent uniform triples in the continuous unit cube and round each axis into equally sized bins. After rounding, incomparability of a pair implies incomparability before rounding. Continuous rank permutations are independent of their respective axis order statistics. In particular, conditioning on distinct bins along an axis leaves the label permutation uniform. Dividing by $k!$ turns the discrete probability of an antichain of $k$ indexed triples into $e_k$. The corresponding continuous probability divided by $k!$ is $L_k$. Thus $e_k\le L_k$. The no-tie contribution is

$$
L_k\prod_{h\in(a,b,c)}\prod_{i=0}^{k-1}(1-i/h),
$$

where the product uses all three axes, including equal lengths. For $k\le14$ and sides at least 14, the formula and the product inequality imply $0\le L_k-e_k\le C_kL_k S$.

No ties give $L_k(1-C_k S)$ with a nonnegative remainder bounded by $L_k C_k^2 S^2/2$, by the first two Bonferroni inequalities applied to the product. A single tied pair on the axis of size $h$ contributes $U_k/h$ times a product of the same kind, using $k-1$ ranks on that axis. Across the three axes this contribution lies between $U_kS-U_k C_k S^2$ and $U_kS$.

An outcome with at least two ties satisfies at least two of the events “these two indexed triples share a bin on this axis.” Distinct events on one axis have joint probability $h^{-2}$, including when the two pairs share one point. Events on separate axes are independent. If $p_1=1/a,p_2=1/b,p_3=1/c$, the union bound on pairs of events is

$$
\binom{C_k}{2}\sum_i p_i^2 + C_k^2 \sum_{i<j}p_ip_j
= \frac{C_k^2}{2} S^2-\frac{C_k}{2}\sum_i p_i^2
\le \left(\frac{C_k^2}{2}-\frac{C_k}{6}\right)S^2.
$$

The event of at least two such ties is determined by the sorted values on the three axes. Indeed, each bin with $t$ values accounts for $\binom{t}{2}$ events on its axis, regardless of labels. Thus the event is independent of the continuous antichain condition, which depends only on the three rank permutations. Since a discrete antichain requires a continuous antichain, its contribution with at least two ties is bounded by the last display times the continuous antichain probability $k! L_k$, divided by $k!$. In particular, for $\Delta_k=L_k-e_k$,

$$
\Delta_k=D_kS+R_k,\qquad -F_k S^2\le R_k\le G_k S^2,
\quad F_k=\frac{L_k C_k^2}{2}+L_k(C_k^2/2-C_k/6),\quad G_k=U_k C_k.
$$

All estimates apply when the sides are at least 14. The checker also compares these inequalities to direct finite-box counts through degree three.

## One fixed rational Hankel witness

Suppose $A_{a,b,c}$ has only real zeros. Its constant coefficient is 1 and its coefficients are nonnegative, so the zeros are strictly negative. Then $P(z)=A_{a,b,c}(z/(abc))=\prod_\ell(1+\lambda_\ell z)$ with $\lambda_\ell>0$. The Newton sums satisfy $s_k=\sum_\ell\lambda_\ell^k=(-1)^{k-1}k[z^k]\log P(z)$. For any real $u_0,\ldots,u_6$, real-rootedness therefore requires

$$
Q(P)=\sum_{i,j=0}^6 u_i u_j s_{2+i+j}
=\sum_\ell\lambda_\ell^2\left(\sum_{j=0}^6 u_j\lambda_\ell^j\right)^2\ge0.
$$

All quantities on the left depend only on degrees at most 14. Apply exact Gaussian elimination to the first six rows of the order-seven shifted Hankel matrix for $L(z)=\sum_{k=0}^{14}L_k z^k$, with $u_6=1$. The six pivots are positive. The resulting rational vector $u$ annihilates those rows and gives $Q(L)<0$. The checker verifies both statements directly. The full vector and exact margin are in the checker’s JSON output.

Write $w_l=\sum_{i+j=l} u_i u_j$. With all series truncated at degree 14, use

$$
\log P=\log L-\sum_{r=1}^7\frac{\Delta(z)^r L(z)^{-r}}{r},\qquad
\Delta(z)=\sum_k\Delta_k z^k.
$$

The first two coefficients of $\Delta$ vanish. The contribution at order $r$ to $Q(P)-Q(L)$ is a linear combination of $[z^m]\Delta(z)^r$ with exact signed multipliers

$$
g_{r,m}=\frac1r\sum_{k=\max(2,m)}^{14}(-1)^k k w_{k-2}[z^{k-m}]L(z)^{-r}.
$$

This contraction takes place before taking any absolute values. For $r=1$ it retains the exact signed linear coefficient of $S$. Its remaining upper bound is $S^2\sum_m\max(g_{1,m}G_m,-g_{1,m}F_m)$. For higher $r$, expand $(DS+R)^r$, writing $D(z)=\sum_k D_k z^k$ and $R(z)=\sum_k R_k z^k$. Evaluate the pure $D^r S^r$ term with the signed multipliers, dropping it only if it is nonpositive. For the other terms, let $E_k=\max(F_k,G_k)$ and $E(z)=\sum_k E_k z^k$. The coefficientwise absolute bound on the term containing $j$ copies of $R$ is

$$
\binom rj [z^m]D(z)^{r-j}E(z)^j S^{r+j}.
$$

Here $D_k\ge0$, checked from the exact counts, so the componentwise convolution bound applies. Contract these terms with $|g_{r,m}|$. This yields an upper-bound polynomial in $S$ that has a signed linear term and nonnegative coefficients at degrees two and above. It is convex on $S\ge0$. For all sides at least $B$, its maximum on $0\le S\le3/B$ is at an endpoint. Exact rational arithmetic gives a strictly negative maximum at $B=23{,}284{,}542$. At $B-1$ the upper bound is positive, so this checker refuses that input. This boundary concerns the sufficient certificate.
