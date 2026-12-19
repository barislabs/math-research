# The logarithmic exponent for products of one fewer factor than the power

Fix an integer $d\ge4$, and write

$$
 k=d-1,\qquad m=d-2,\qquad N=n^{1/d},\qquad L=\log\log N,
 \qquad t=\frac{m-1}{m\log m},\qquad I(z)=1-z+z\log z.
$$

For each fixed $d$ there is a constant $C_d>0$ such that, for all sufficiently large $n$,

$$
 \frac{N^k}{(\log N)^{kI(t)}L^{C_d}}
 \ll_d n-F_{k,d}(n)\le n-f_{k,d}(n)
 \ll_d \frac{N^k L^{C_d}}{(\log N)^{kI(t)}}.
$$

Here $F_{k,d}(n)$ is the largest size of a subset of $\{1,\ldots,n\}$ containing no $k$ distinct elements whose product is a perfect $d$th power. For $f_{k,d}(n)$ even repeated factors are forbidden. See the [elementary argument](Direct.md) for the original convention on repetitions. The upper bound below allows repetitions, and the lower bound uses distinct integers. This resolves the lower-bound question in the range $k=d-1$ of [Fleiner, Juhász, Kövér, Pach and Sándor, Problem 34](https://www.research-collection.ethz.ch/server/api/core/bitstreams/1948a85b-de64-4a27-a516-1f024db571c8/content#page=24). [Yang and Zhao](https://arxiv.org/abs/2608.11921) cover $k=2$, and [Chae, Yip and Yoo](https://arxiv.org/abs/2612.24757) cover $d\mid k$. The related exponent $I(mt)=mI(t)$ occurs in the $m$-dimensional multiplication-table estimates of [Ford for $m=2$](https://annals.math.princeton.edu/2008/168-2/p01) and [Koukoulopoulos for $m\ge3$](https://dms.umontreal.ca/~koukoulo/documents/publications/gen_mult_tables.pdf#page=2). The deficit exponent proved here is $kI(t)$.

We use $L^{O_d(1)}$ to denote factors bounded above by a fixed power of $L$, up to a constant depending on $d$, and $L^{-O_d(1)}$ for reciprocal bounds. Write $\omega(u)$ for the number of distinct prime divisors of $u$. We use the prime number theorem, [Mertens' estimate for the reciprocal prime sum](https://tenenb.perso.math.cnrs.fr/PPP/Mertens.pdf), and the elementary moment bound

$$
 \sum_{u\le X} z^{\omega(u)}\ll_z X(\log X)^{z-1}\qquad(z>0\text{ fixed},\ X\ge2).
 \tag{1}
$$

To see (1), put $g(u)=z^{\omega(u)}$. The positive Euler product gives
$\sum_{u\le X}g(u)/u\le\prod_{p\le X}(1+z/(p-1))\ll_z(\log X)^z$.
For $p^a\Vert u$, write $u=p^a b$ with $p\nmid b$ and use $g(u)=zg(b)$. Since $\log u=\sum_{p^a\Vert u}a\log p$, summing and dropping $p\nmid b$ bounds $\sum_{u\le X}g(u)\log u$ by

$$
 z\sum_{b\le X}g(b)\sum_{p^a\le X/b}a\log p
 \ll_z X\sum_{b\le X}g(b)/b.
$$

The inner sum is $O(X/b)$ by Chebyshev's bound for $\sum_{p\le Y}\log p$, since the terms with $a\ge2$ cost $O(\sqrt{Y}(\log(2Y))^2)$ for $Y=X/b$. For $u>\sqrt X$ use $\log u\ge\tfrac12\log X$; the remaining unweighted sum is $\ll_z\sqrt X(\log X)^z$ by the harmonic bound. This proves (1).

## Upper bound

In a perfect power tuple $a_1\cdots a_k=x^d$, with all $a_i\le n$, write $a_i=s_i^2r_i$ with $r_i$ squarefree. For a prime of $x$, let $v=v_p(x)$, $e_i=v_p(a_i)$, $h=\sum_i\lfloor e_i/2\rfloor$, and let $o$ count odd $e_i$. As in [Direct.md](Direct.md),

$$
 h-v=((d-2)v-o)/2\ge0,
$$

and equality occurs only for $v=1$ with exponent pattern $(2,1,\ldots,1)$ or $(3,0,1,\ldots,1)$, up to permutation. In particular $E=\prod_i s_i/x$ is a positive integer.

Fix $A_0>kI(t)+1$, put $T=(\log N)^{A_0}$, and apply the first three deletions of [Proof.md](Proof.md) with $\eta=T^{-d}$ and $G=\lceil T^d\rceil$. Their costs add to $O_d(N^k/T)$. Indeed, the cost coefficients there are $1/T$, $T^{k-1}\eta^{k/d}=1/T$ and $1/(LG)$, where the lower-bound factor denoted by $L$ in that proof is now $T^{-k}$. For each surviving tuple all of its entries satisfy

$$
 N/T^k\le s_i\le TN,\qquad N^m/T^{d+2}\le r_i\le T^{2k}N^m,
 \qquad E\le T^k,\qquad \gcd(s_i,r_i)\le G.
 \tag{2}
$$

The bounds for $r_i$ follow from $\eta n<a_i\le n$ and the bounds for $s_i$.

Let $D$ be the factor of $x$ supported on the primes with $h>v$ or with the equality pattern containing a 3. If $h>v$, then $(d-2)v=2(h-v)+o\le(d+1)(h-v)$, giving $v\le3(h-v)$. The product of the strict-case factors of $x$ divides $E^3$. In the equality case containing a 3 the prime divides $\gcd(s_i,r_i)$ at the index with exponent 3. Such primes contribute only to the first power in $x$, so $D\le E^3G^k\le (\log N)^{O_d(1)}$. Let $b_i$ be the product of the primes outside $D$ that are doubled in position $i$. These primes account for $x/D=\prod_i b_i$, and $s_i/b_i\mid D^d$. Thus $b_i$ is between $N$ divided by a fixed power of $\log N$ and $N$ multiplied by a fixed power of $\log N$.

Write $\tau_k(U)$ for the number of ordered factorizations of $U$ into $k$ positive integers. If $D_0=(\log N)^{C}$ is a fixed power such that $D\le D_0$ for all remaining tuples, positivity and multiplicativity give

$$
 \sum_{D\le D_0}\frac{\tau_k(D^d)}{D}
 \le \prod_{p\le D_0}\left(\sum_{v\ge0}\binom{dv+k-1}{k-1}p^{-v}\right)
 \ll_d (\log D_0)^{\binom{d+k-1}{k-1}}=L^{O_d(1)}.
 \tag{3}
$$

The local factor is $1+\binom{d+k-1}{k-1}/p+O_d(p^{-2})$, using the polynomial growth of the binomial coefficient in $v$ for the terms with $v\ge2$. Mertens' estimate bounds the product.

Put $A=\sum_i\omega(s_i)$ and $B=\sum_i\omega(r_i)$.

For tuples with $A\le ktL$, first fix $D$ and the ordered assignment of its prime powers to the $a_i$, of which there are at most $\tau_k(D^d)$. Group each $b_i$ into dyadic intervals $[Y_i,2Y_i)$. There are $O_d(L^k)$ boxes within the ranges from (2). A box containing a candidate has $\prod_i Y_i\le\prod_i b_i=x/D\le N^k/D$. Since $0<t<1$ and $\sum_i\omega(b_i)\le A\le ktL$, a candidate is counted with weight at least 1 by $t^{\sum_i\omega(b_i)-ktL}$. The moment bound (1) shows that the number in such a box is at most

$$
 \ll_d \Big(\prod_i Y_i\Big)\exp\{k(t-1-t\log t)L\}
 \le \frac{N^k}{D}\exp\{-kI(t)L+O_d(1)\}.
$$

Here $\log\log Y_i=L+o(1)$ uniformly. The regular primes of each $a_i$ are determined by the $b_i$, so this counts all ordered tuples. Summing over boxes, assignments and $D$ using (3) costs at most $N^k\exp(-kI(t)L)L^{O_d(1)}$ when we delete one entry per tuple.

For tuples with $A\ge ktL$, set

$$
 W_i=t^{\omega(s_i)}(mt)^{\omega(r_i)},\qquad \lambda=\log t+m\log(mt)>0.
$$

For positivity, $mt=(m-1)/\log m\ge\sqrt m$ by $\sinh u\ge u$ at $u=\tfrac12\log m$. Thus $\lambda=(m+1)\log(mt)-\log m>0$ for $m\ge2$. A prime outside $E$ that divides the tuple has equality $h=v=1$, so it contributes one to $A$ and $m$ to $B$, including in the pattern containing a 3. A prime of $E$ contributes at most $k$ to $A$. Hence $B\ge m(A-k\omega(E))$. Put $C_1=(mt)^{mk}>1$. Using $\prod_i s_ir_i=x^k/E$, we get

$$
 \prod_i\frac{W_i}{s_ir_i}\ge x^{-k}\exp(\lambda A)\frac{E}{C_1^{\omega(E)}}
 \gg_d N^{-k^2}\exp(kt\lambda L).
$$

Indeed $E/C_1^{\omega(E)}\ge\prod_{p<C_1}(p/C_1)>0$, as the factors from primes $p\ge C_1$ are at least 1. Some entry therefore has

$$
 \frac{W_i}{s_ir_i}\ge c_d N^{-k}\exp(t\lambda L)
 \tag{4}
$$

for some constant $c_d>0$ depending only on $d$. Remove every integer in the windows (2) satisfying (4). In each dyadic box for $(s,r)$, (1) bounds the sum of $t^{\omega(s)}(mt)^{\omega(r)}/(sr)$ by $O_d(\exp((t+mt-2)L))$, using $1/(sr)\le1/(Y_sY_r)$ on a box with lower bounds $Y_s,Y_r$. There are $O_d(L^2)$ boxes. Dividing by the threshold in (4), the total cost is at most

$$
 \ll_d N^kL^2\exp((t+mt-2-t\lambda)L)
   =N^kL^2\exp(-kI(t)L)
$$

The equality follows from $t\lambda=t\log t+mt\log(mt)$ and $I(mt)=mI(t)$, the latter by $mt\log m=m-1$. The two final removals cover all remaining ordered tuples, including repetitions, establishing the upper bound for $n-f_{k,d}(n)$.

## Lower bound

We construct disjoint tuples of $k$ distinct entries. For pairwise coprime squarefree integers $b_1,\ldots,b_k\in[N/2,N]$, put

$$
 a_i=b_i\prod_{j=1}^k b_j.
$$

These are distinct and at most $N^{k+1}=n$. Their product is $(\prod_j b_j)^d$. The square root of the largest square dividing $a_i$ is $b_i$. The remaining squarefree factor is $\prod_{j\ne i}b_j$. To obtain many disjoint tuples it is enough to produce many ordered choices of the $b_j$ for which each such remaining product has few factorizations into $m$ integers in $[N/2,N]$.

For each colour $i\in\{1,\ldots,k\}$, sample $\ell=\lfloor tL\rfloor$ labelled primes independently from the interval

$$
 L^{2k+4}<p\le\exp((\log N)/L^2)
$$

with each prime's probability proportional to $1/p$. Write $\mu$ for the reciprocal prime sum on this interval. Mertens' estimate gives $\mu=L+O_d(\log L)$. The probability of a repeated prime among all the $k\ell$ slots is at most $\binom{k\ell}{2}\mu^{-2}\sum_{p>L^{2k+4}}p^{-2}=O_d(L^{-2k-4})$.

Assign each prime the bin $h=\lfloor\log\log p\rfloor$. For all sufficiently large $N$ the bins are nonnegative and at most $\lfloor L\rfloor$. For one colour, realise the prime samples by the inverse distribution function on $\ell$ independent uniform variables on $[0,1]$, with the primes ordered increasingly. Partition $[0,1]$ into $\ell$ consecutive intervals of equal length and let $A_j$ be their occupancies. The vector $(A_1,\ldots,A_\ell)$ is invariant in law under cyclic shifts. There is a cyclic shift for which all partial sums of $(A_j-1)_{j=1}^\ell$ are nonpositive, obtained by starting after an index maximising the partial sum of the unshifted sequence. Its total is zero, so the bound also holds after wrapping. Consequently with probability at least $1/\ell$ the original occupancies satisfy $\sum_{j\le J}A_j\le J$ for every $J$. On this event at most $\lceil\ell u\rceil$ uniform variables lie in $[0,u]$, simultaneously for every $u\in[0,1]$.

Taking $u$ to be the harmonic sampling probability of selecting a prime with bin at most $h$ shows that the colour has at most $th+C_2\log L$ slots in bins at most $h$, with a fixed constant $C_2$ depending only on $d$. Indeed Mertens' estimate bounds the numerator of $u$ by $h+O_d(1)$, and the denominator is $L+O_d(\log L)$, giving $\ell u\le th+O_d(\log L)$ uniformly for $0\le h\le\lfloor L\rfloor$. Independence across colours gives probability at least $\ell^{-k}$ of these prefix bounds for every colour. Subtracting the collision probability, the event of both distinctness and these prefix bounds has probability $\gg_d L^{-k}$. Call it the good sampling event.

For each colour let $B_i$ be the product of its sampled primes. Append a prime $q_i\in[N/(2B_i),N/B_i]$, giving $b_i=q_iB_i$. Since $B_i\le N^{\ell/L^2}=N^{O_d(1/L)}$, the $q_i$ all exceed $\sqrt N$ for sufficiently large $N$. They can be made distinct, and the prime number theorem counts $(1+o(1))N/(2B_i\log N)$ choices per colour uniformly, even after excluding up to $k-1$ previously chosen primes.

### Counting balanced reassignments of sampled primes

Fix one omitted colour, leaving $m$ colours. In any factorization of $\prod_{j\ne i}b_j$ into $m$ factors in $[N/2,N]$, no factor contains two of the primes $q_j>\sqrt N$, so each factor contains exactly one. Label the new factors by these primes. The sampled small primes are reassigned to the $m$ colours. For each colour, the change in the sum of the logarithms of its small primes has absolute value at most $\log 2$, since both the old and new factors are in $[N/2,N]$ and contain the same $q_j$. This necessary condition involves only the small primes. Let $Z_i$ count all assignments of the slots in these $m$ colours satisfying that condition. We will show

$$
 \mathbb E[\mathbf1_{\mathrm{good}} Z_i]\le L^{O_d(1)}.
 \tag{5}
$$

For a given assignment, draw one edge for each moved slot between its old and new colours, with weight equal to its bin. Allow multiple edges, and keep track of the direction of each move. Process these edges in decreasing order of bin, with a fixed tie-breaking order, keeping an edge when it connects two previously separate components. The kept edges form a forest. Record their slots, destinations and bins. There are at most $m-1$ such edges, so at most $L^{O_d(1)}$ possible records. For an edge that is not kept, its endpoints are connected by kept edges of bins at least its own bin. The same condition on destinations is automatic for unchanged slots.

Fix a candidate record without conditioning on its occurrence. Condition only on the primes in slots outside that record. If the good event is possible, these non-kept slots alone satisfy all prefix bounds, since removing slots can only decrease the counts. For each integer $h\ge0$, let $c_j(h)$ be the size of the component of old colour $j$ in the forest of kept edges with bins at least $h$. The log of the number of possible destinations of all non-kept slots is at most $\sum \log c_j(h)$ summed over those slots and their bins. For each $j$ the function $h\mapsto\log c_j(h)$ is weakly decreasing and eventually zero. Discrete summation by parts with the prefix bound $th+C_2\log L$ therefore bounds this sum by

$$
 t\sum_{h\ge0}\sum_{C\text{ a component at }h}|C|\log|C|+O_d(\log L).
$$

For clarity, the bound per colour follows by multiplying its prefix bound by the nonnegative successive differences of $\log c_j(h)$ and summing. The constant error is at most $C_2\log L\log m$ per colour. For $2\le r\le m$, $t r\log r\le r-1$, because $(r-1)/(r\log r)$ is decreasing on $(1,\infty)$. The inequality also holds for $r=1$. Summing $|C|-1$ over components counts the kept edges present at each threshold. Thus the log count is at most

$$
 \sum_{e\text{ kept}}(h_e+1)+O_d(\log L),
 \tag{6}
$$

where $h_e$ is the recorded bin of edge $e$.

Now fix any one such choice of non-kept destinations. Cut the forest at a kept edge $e$, and take one of the resulting sides of its original component. Summing the log changes over those colours, all other kept edges cancel or have both endpoints outside. The kept prime for $e$ enters with coefficient $1$ or $-1$, and every non-kept contribution is fixed under the conditioning. Since the summed change has absolute value at most $m\log2$, the logarithm of the prime for $e$ lies in a fixed interval of length at most $2m\log2$, independent of every other kept prime. With the bin requirement $h_e$, the harmonic mass of the eligible primes is $O_d(e^{-h_e})$ by the Chebyshev upper bound for primes in an interval $[y,O_d(y)]$, with $\log y\ge e^{h_e}$ after intersecting with the bin. Its sampling probability is at most $O_d(e^{-h_e})$ as $\mu\ge1$ for large $N$. Conditional independence of the kept slots gives a probability bound $O_d(\exp(-\sum_e h_e))$ for all these cut constraints. By (6), the conditional expected number of assignments for this record and the good event is bounded by $L^{O_d(1)}$. Records whose non-kept primes already violate the prefix bounds contribute zero. Summing the bound over records proves (5).

By (5), Markov's inequality and the union bound over the $k$ choices of omitted colour, the probability of a good sample with any $Z_i>L^{C_3}$ is $O_d(L^{-k-2})$ for a sufficiently large constant $C_3$ depending only on $d$. Hence the event that the sample is good and all $Z_i\le L^{C_3}$ has probability $\gg_d L^{-k}$. Neither this event nor any $Z_i$ depends on the $q_j$. For each sample so retained, the uniform prime count for the $q_j$ bounds their number of allowable choices below by a positive constant times $N^k/((\log N)^k\prod_j B_j)$. As the sampling probability of a labelled sample equals $\mu^{-k\ell}/\prod_j B_j$, summing over retained samples and dividing by at most $(\ell!)^k$ labellings per ordered tuple of integers gives

$$
 \#\{\text{retained ordered integer tuples}\}
 \gg_d L^{-k}\left(\frac{N}{\log N}\frac{\mu^\ell}{\ell!}\right)^k
   \gg_d N^k\exp(-kI(t)L)L^{-O_d(1)}
$$

The last bound is Stirling's formula with $\ell=tL+O(1)$ and $\mu=L+O_d(\log L)$, so the error in the logarithm is $O_d(\log L)$.

Consider any vertex from a retained tuple. It determines its own $b_i$ and the product of the other $m$ factors. Every other retained ordered tuple containing that vertex gives one of the factorizations bounded by $Z_i$, up to permuting the tuple. The prime factorization and the anchors of the original tuple identify the new factorization with a reassignment of the original slots. Hence each vertex is in at most $k!L^{C_3}$ retained ordered tuples. Greedily choose disjoint tuples of vertices. Each chosen tuple rules out at most $k\cdot k!L^{C_3}$ of the counted tuples, giving a matching of size at least a constant times $N^k\exp(-kI(t)L)L^{-O_d(1)}$. Each member of this matching contains $k$ distinct entries in $[n]$ forming a perfect $d$th power product. Any admissible set for $F_{k,d}(n)$ must omit an entry from each, proving the lower bound for $n-F_{k,d}(n)$.
