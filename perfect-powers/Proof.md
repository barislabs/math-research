# Products of one fewer factor than the power

Fix an integer $d\ge4$, and put $k=d-1$. With the definitions of Fleiner, Juhász, Kövér, Pach and Sándor, we prove

$$
 \frac{n^{k/d}}{(\log n)^k}\ll_d n-F_{k,d}(n)
 \le n-f_{k,d}(n)=o_d(n^{k/d}).
$$

Here $[n]=\{1,\ldots,n\}$, and $F_{k,d}(n)$ and $f_{k,d}(n)$ are the maximum sizes of subsets avoiding a product of $k$ elements that is a perfect $d$th power. For $F$ the elements must be distinct. For $f$ repetitions are allowed. There are no exempt repeated solutions of the original definition in this range, since an exemption requires a partition into blocks of size $d$. The result disproves the proposed lower bound for $k=d-1$ in [Problem 34 of the journal article](https://www.research-collection.ethz.ch/server/api/core/bitstreams/1948a85b-de64-4a27-a516-1f024db571c8/content#page=24), numbered 28 in the [preprint](https://arxiv.org/pdf/2405.12088#page=27). [Yang and Zhao](https://arxiv.org/abs/2608.11921) previously answered the general question negatively through an increase over the proposed upper bound for $k=2,d\ge4$. [Chae, Yip and Yoo](https://arxiv.org/abs/2612.24757) treat $d\mid k$.

## The upper bound with repetitions

Write any positive integer $a$ uniquely as $s(a)^2r(a)$ with $r(a)$ squarefree. Consider a tuple $a_1,\ldots,a_k$ with product $x^d$, where $x$ is positive. Write $s_i=s(a_i)$, $r_i=r(a_i)$. For a prime $p\mid x$ let $v=v_p(x)$, $e_i=v_p(a_i)$, $h=\sum_i\lfloor e_i/2\rfloor$, and let $o$ count odd $e_i$. Then

$$
 h-v=\frac{(d-2)v-o}{2},\qquad o\le d-1.
$$

For $v=1$ the right-hand side is at least $-1/2$, so $h\ge v$. For $v\ge2$ it is at least $(d-3)/2>0$. Equality $h=v$ therefore requires $v=1$ and $h=1$. Exactly one entry $e_i$ is then 2 or 3. If it is 2, all other entries are 1, since they are at most 1 and the total is $d$. If it is 3, exactly one other entry is 0 and the rest are 1. In particular

$$
 E=\frac{\prod_i s_i}{x}=\prod_i\frac{s_i}{a_i^{1/d}}
$$

is a positive integer. The same conclusion holds when $x=1$, with all factors equal to 1.

Put $N=n^{1/d}$, $\alpha=k/d$. We use the elementary tail bound $\sum_{j\ge u}j^{-2}\le 2/u$ for real $u>0$, with $j$ ranging over positive integers. For $X\ge1$, $U>0$, the number of $a\le X$ with $s(a)\ge U a^{1/d}$ is $O_d(X^\alpha/U)$. Indeed, in a dyadic interval $Y/2<a\le Y$, each eligible $s$ is at least $U(Y/2)^{1/d}$ and supports at most $Y/s^2$ integers. Summing first over $s$ and then over $Y=X,X/2,\ldots$ gives the bound.

Fix $T>1$, $0<\eta<1$ and an integer $G\ge1$. Remove the following integers from $[n]$.

1. Remove all $a$ with $s(a)\ge T a^{1/d}$, at a cost $O_d(n^\alpha/T)$.
2. Remove all $a\le\eta n$ with $s(a)\ge T^{-(k-1)}a^{1/d}$, at a cost $O_d(T^{k-1}\eta^\alpha n^\alpha)$. For $\eta n<1$ this set is empty.
3. Set $L=T^{-(k-1)}\eta^{1/d}$. Remove all $a$ with $s(a)\ge LN$ and $\gcd(s(a),r(a))>G$, at a cost $O(n^\alpha/(LG))$. To count these, sum over integers $g>G$ dividing both $s(a)$ and $r(a)$. Write $s(a)=gt$, $r(a)=gu$. The number for a fixed $g$ is bounded by
   \[
   \sum_{t\ge LN/g}\frac{n}{g^3t^2}\le\frac{2n}{LN g^2}.
   \]
   Summation over $g>G$ gives the estimate.

If a perfect power tuple survives these three removals, every ratio $s_i/a_i^{1/d}$ is less than $T$, and their product is $E\ge1$. Hence each ratio is at least $T^{-(k-1)}$. By the second removal every $a_i>\eta n$. Thus $LN\le s_i\le TN$, $E\le T^k$, and $\gcd(s_i,r_i)\le G$ for every $i$.

We now describe the prime factors of the surviving tuple. A prime with $h>v$ divides $E$, so its contribution to any squarefree $r_i$ divides $E$. For a prime with the equality pattern $(3,0,1,\ldots,1)$ up to permutation, the entry of exponent 3 contributes the prime to both $s_j$ and $r_j$ for the corresponding index $j$. The product of all primes of this type therefore divides $\prod_j\gcd(s_j,r_j)$, which is at most $G^k$. Their contribution to any $r_i$ is bounded by the same number. For each $j$, let $u_j$ be the product of the remaining primes whose only exponent 2 is at index $j$. These primes have exponent 1 at all other indices. In particular $u_j\mid s_j$. It follows that every $r_i$ has the form

$$
 r_i=c_i\prod_{j\ne i}u_j,
 \qquad 1\le c_i\le T^kG^k,\qquad 1\le u_j\le TN.
$$

Empty products have value 1. The proof uses positions in the tuple and applies when some $a_i$ coincide.

For an integer $M\ge1$, let $\mathcal M_j(M)$ be the set of products of $j$ positive integers at most $M$. The classical multiplication-table theorem of Erdős gives $|\mathcal M_2(M)|=o(M^2)$, so for fixed $j\ge2$,

$$
 |\mathcal M_j(M)|\le M^{j-2}|\mathcal M_2(M)|=o(M^j).
$$

See [Ford's notes, §2.3](https://ford126.web.illinois.edu/lectnotes_2025.pdf#page=29) for the multiplication-table problem and stronger estimates. A short proof of the required qualitative estimate is included below.

As a fourth removal, remove every $a\le n$ for which $s(a)\le TN$ and $r(a)\in c\mathcal M_{k-1}(\lfloor TN\rfloor)$ for some integer $1\le c\le T^kG^k$. Since $k-1\ge2$, the number removed is at most

$$
 \lfloor TN\rfloor\lfloor T^kG^k\rfloor\cdot|\mathcal M_{k-1}(\lfloor TN\rfloor)|
 = o_{d,T,G}(N^k).
$$

The form of each surviving $r_i$ would put its $a_i$ in this fourth removal. Thus the complement of the four removed sets has no forbidden tuple, including with repetitions.

For any $\varepsilon>0$, choose $T$ sufficiently large that the coefficient of $n^\alpha$ in the first estimate is at most $\varepsilon/4$. Next choose $\eta$ sufficiently small for the same bound in the second estimate, then choose $G$ sufficiently large for the third. Keeping those choices fixed, the fourth removal costs at most $(\varepsilon/4)n^\alpha$ for all sufficiently large $n$. This proves $n-f_{k,d}(n)=o_d(n^\alpha)$.

## Matching construction for the lower bound up to logarithms

For each $k$-element set of distinct primes at most $N$, let $R$ be their product. Use the $k$ integers $pR$ for $p$ in the set. They are distinct, at most $N^{k+1}=n$, and their product is $R^{k+1}=R^d$. Each vertex has radical $R$, so different prime sets give disjoint tuples. At least one integer must be deleted per tuple. As $\pi(N)\gg N/\log N$, this proves

$$
 n-F_{k,d}(n)\ge\binom{\pi(N)}{k}\gg_d\frac{n^{k/d}}{(\log n)^k}.
$$

The lower bound for the prime-counting function here is already available from Chebyshev's theorem.

## Elementary multiplication-table estimate

For a fixed nonempty finite set $P$ of primes, write $\mu=\sum_{p\in P}p^{-1}$ and $w(m)=\#\{p\in P:p\mid m\}$. As $Y\to\infty$, the proportion of $m\le Y$ with any prescribed residues modulo $\prod_{p\in P}p$ tends to its uniform proportion. Thus $w$ has limiting mean $\mu$ and limiting variance $\sum_{p\in P}p^{-1}(1-p^{-1})\le\mu$ by the Chinese remainder theorem. The limiting upper proportion with $w(m)<3\mu/4$ is at most $16/\mu$, and the same bound holds for $w(m)\ge5\mu/4$.

Among ordered pairs $(a,b)$ with $1\le a,b\le M$, the average of $w(\gcd(a,b))$ is at most $\sum_{p\in P}p^{-2}\le1$. The proportion with $w(\gcd(a,b))>\mu/4$ is at most $4/\mu$. The pairs with either factor below the $3\mu/4$ threshold or excessive overlap therefore have limiting upper proportion at most $36/\mu$, and their number also bounds the number of distinct products they generate. For every other pair,

$$
 w(ab)=w(a)+w(b)-w(\gcd(a,b))\ge5\mu/4.
$$

Among all integers up to $M^2$ the latter condition has limiting upper proportion at most $16/\mu$. Consequently $\limsup_{M\to\infty}|\mathcal M_2(M)|/M^2\le52/\mu$ for each fixed $P$. Euler's divergence of the sum of prime reciprocals allows $\mu$ to be arbitrarily large, proving the estimate.
