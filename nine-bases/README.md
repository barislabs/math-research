# Repeated final digits of squares

**Theorem.** In base $B\ge2$, the lengths of constant nonzero suffixes of squares are bounded exactly when

$$
B\in E=\{2,4,6,10,12,20,28,42,60\}.
$$

For each $B\notin E$, a single digit works at every length. This is the classification conjectured by Borade and Mayle. Kiri8128 gave the same list and pursued an interval argument with odd squares, leaving the composite coprimality case open. [Borade and Mayle, §6](https://cs.uwaterloo.ca/journals/JIS/VOL24/Mayle/mayle3.pdf#page=10) · [Kiri8128, footnote 4](https://kiri8128.hatenablog.com/entry/2025/09/09/225217)

**Proof.** Write $R_j=1+B+\cdots+B^{j-1}$. A square ends in $j$ copies of $a$ exactly when $aR_j$ is a square modulo $B^j$. Since $(1-B)R_j=1-B^j$, multiplying by the unit square $(1-B)^2$ replaces $aR_j$ by $D=a(1-B)$ modulo $B^j$.

It suffices that $D$ be a nonzero square modulo every odd prime dividing $B$, and that $D\equiv1\pmod8$ if $B$ is even. Hensel’s lemma lifts the odd-prime roots. At 2, start with the root 1 modulo 8. For $r\ge3$ and odd $x$, the squares of $x$ and $x+2^{r-1}$ differ by $2^r$ modulo $2^{r+1}$, so one gives the next root. The Chinese remainder theorem combines the roots.

The digit $a=1$ works if $B$ is odd or divisible by 8. Otherwise take $a=b^2-B$, where $\gcd(b,B)=1$ and $B<b^2<2B$. Then $0<a<B$, $D\equiv b^2$ modulo each odd prime dividing $B$, and $D\equiv(1-B)^2\equiv1\pmod8$ because $b$ is odd.

If $B\ge6400$ and has $k$ distinct prime factors, then $B/4^k\ge25/4$. For $k\le5$ use $6400/4^5=25/4$. For $k\ge6$ use $30030/4^6>25/4$, since 30030 is the product of the first six primes and every additional prime exceeds 4. Thus $(\sqrt B,\sqrt{2B})$ is longer than $2^k$. Kanold’s bound places a coprime integer $b$ in that interval. [Kanold’s bound, stated by McMullen, Theorem 9.2](https://people.math.harvard.edu/~ctm/papers/home/text/papers/spin/spin.pdf#page=30)

For even $B<6400$ with $8\nmid B$, the finite check finds such a $b$ except in $E$ and four other bases. The pairs $(B,a)=(54,19),(66,31),(130,79),(170,111)$ satisfy the same local tests. For each $B\in E$ and $1\le a<B$, the check verifies that $D$ has no square root modulo some divisor of $B^6$. This rules out runs of length six or more in those nine bases. [Finite certificate](verify.py)

The Lean formalisation proves the coprime-interval bound directly, using inclusion–exclusion and a union bound for bases with few prime factors. [Lean proof](../Proofs/BoradeMayle.lean) · [Verification](../VERIFICATION.md)
