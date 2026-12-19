# Products of one fewer factor than the power

Fix an integer $d\ge4$ and put $k=d-1$. We prove

$$
 \frac{n^{k/d}}{(\log n)^k}\ll_d n-F_{k,d}(n)
 \le n-f_{k,d}(n)=o_d(n^{k/d}).
$$

Here $F_{k,d}(n)$ and $f_{k,d}(n)$ are the maximum sizes of subsets of $\{1,\ldots,n\}$ avoiding a product of $k$ elements that is a perfect $d$th power. For $F$ the elements must be distinct. For $f$ repetitions are allowed. The original definition exempts tuples partitionable into blocks of $d$ copies of one value per block, which cannot occur for $k=d-1$.

This gives a negative answer for $k=d-1$ to the lower bound in [Fleiner, Juhász, Kövér, Pach and Sándor, Problem 34](https://www.research-collection.ethz.ch/server/api/core/bitstreams/1948a85b-de64-4a27-a516-1f024db571c8/content#page=24), numbered 28 in the [preprint](https://arxiv.org/pdf/2405.12088#page=27). [Yang and Zhao](https://arxiv.org/abs/2608.11921) previously showed that the proposed upper bound fails for $k=2,d\ge4$. [Chae, Yip and Yoo](https://arxiv.org/abs/2612.24757) treat $d\mid k$.

## The upper bound with repetitions

Write $a=s(a)^2r(a)$, with $s(a),r(a)$ positive integers and $r(a)$ squarefree. Suppose $a_1\cdots a_k=x^d$ with $1\le a_i\le n$ and $x>0$. For a prime $p\mid x$ put $v=v_p(x)$, $e_i=v_p(a_i)$, $h=\sum_i\lfloor e_i/2\rfloor$, and let $o$ be the number of odd $e_i$. Since $\sum_i e_i=dv$,

$$
 h-v=\frac{(d-2)v-o}{2},\qquad o\le d-1.
$$

For $v=1$ the right-hand side is at least $-1/2$, so $h\ge v$. For $v\ge2$ it is at least $(d-3)/2>0$. Equality $h=v$ therefore forces $v=h=1$ and $o=d-2=k-1$. In equality exactly one $s(a_i)$ contains $p$, and exactly $k-1$ of the $r(a_i)$ contain $p$. Hence

$$
 E=\frac{\prod_i s(a_i)}{x}=\prod_i\frac{s(a_i)}{a_i^{1/d}}
$$

is a positive integer. The conclusion also holds for $x=1$, when every $a_i=1$.

Put $N=n^{1/d}$, and fix $T>1$. First remove all $a$ with $s(a)\ge T a^{1/d}$. For each $s\le TN$, the admissible $r$ satisfy $T^d s^2 r\le s^d$, so their number is at most $s^{d-2}/T^d$. Summing over those $s$ costs at most $(TN)^{d-1}/T^d=N^k/T$. For $s>TN$ there are at most $n/s^2$ choices of $r$. The sum over these $s$ is at most $2n/(TN)=2N^k/T$ by comparison with the integral of $t^{-2}$. The first removal costs at most $3N^k/T$.

In any tuple surviving the first removal, each ratio $s(a_i)/a_i^{1/d}$ is less than $T$, and their product is $E\ge1$. Thus every ratio is at least $T^{1-k}$. In particular all surviving tuple members satisfy

$$
 s(a_i)\le TN,\qquad r(a_i)\le T^{2(k-1)}N^{d-2},\qquad E\le T^k.
$$

Now fix a finite set $P$ of primes. Write $w(m)=\#\{p\in P:p\mid m\}$ and $\mu=\sum_{p\in P}p^{-1}$. For each $p\in P$ that divides some $s(a_i)$ but does not divide $E$, the equality case above applies. Its count on the $r(a_i)$ side is exactly $k-1$ times its count on the $s(a_i)$ side. A prime dividing $E$ occurs in at most $k$ of the latter. Consequently

$$
 \sum_i w(r(a_i))\ge (k-1)\left(\sum_i w(s(a_i))-k w(E)\right).
$$

The bound $E\le T^k$ gives $w(E)\le W=k\log T/\log 2$, independently of $P$ and $n$. Choose $\mu>8W$. If every $w(s(a_i))\ge3\mu/4$ and every $w(r(a_i))\le5\mu/4$, the right-hand side is at least $(k-1)k(3\mu/4-W)>5k\mu/4$, since $k-1\ge2$. This contradicts the upper bound on the left-hand side.

In the second removal, among all $a\le n$ with $s(a)\le TN$ and $r(a)\le T^{2(k-1)}N^{d-2}$, remove those with $w(s(a))<3\mu/4$ or $w(r(a))>5\mu/4$. The preceding inequality shows that no perfect power tuple survives the two removals. Both estimates count positions, so they apply to tuples with repetitions.

For fixed $P$, the mean square of $w(m)-\mu$ on $1\le m\le Y$ tends to $\sum_{p\in P}p^{-1}(1-p^{-1})\le\mu$ as $Y\to\infty$. Indeed, expand the square and use the limiting frequencies $1/p$ and $1/(pq)$ for divisibility by a prime and by a pair of distinct primes. Those frequencies follow from counting multiples. The upper limiting proportion of integers with either specified one-sided deviation of at least $\mu/4$ is at most $16/\mu$. Counting pairs $(s,r)$ in the indicated rectangle, whose side lengths both tend to infinity, therefore gives an upper limit of $32 T^{2k-1}/\mu$ for the second removal's size divided by $N^k$. We have used $a=s^2r$ and may count all pairs, without requiring squarefreeness when estimating their number.

Given $\varepsilon>0$, choose $T>1$ with $3/T<\varepsilon/2$. Then fix $P$ with $\mu>\max(8W,64 T^{2k-1}/\varepsilon)$, using Euler's divergence of the reciprocal prime sum. For all sufficiently large $n$ the second removal costs at most $(\varepsilon/2)N^k$. Together the removals cost at most $\varepsilon N^k$, proving the upper bound for $n-f_{k,d}(n)$.

## Lower bound up to logarithms

For each $k$-element set of distinct primes at most $N$, let $R$ be their product and use the $k$ integers $pR$ from the primes in that set. They are distinct, at most $N^{k+1}=n$, and their product is $R^{k+1}=R^d$. Each vertex has radical $R$, so the tuples from different prime sets are disjoint. At least one integer must be deleted per tuple. Chebyshev's bound $\pi(N)\gg N/\log N$ gives

$$
 n-F_{k,d}(n)\ge\binom{\pi(N)}{k}\gg_d\frac{n^{k/d}}{(\log n)^k}.
$$
