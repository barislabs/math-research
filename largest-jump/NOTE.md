# The deficit of the largest adjacent jump in a 132-avoider

Directed by Baris Ari · BarisLabs. Proof and code by Codex GPT-6.2 Sol, with coordination and review by GPT-6.3 Astra.

Let $\pi$ be uniform among the 132-avoiding permutations of size $n$, and define
$$
D_n=n-\max_i|\pi(i+1)-\pi(i)|.
$$
For $n=1$ take the empty maximum to be zero. Nadler studies adjacent differences. Here the survival event $D_n\ge d$ asks that **every** jump be at most $n-d$. Its threshold moves with $n$, so estimates for a fixed jump size do not give this survival law. We use the Catalan decomposition and endpoint counts, with credit to Mayama–Akita, §2 and Theorem 2.4, and their first-rank formula. [Nadler, arXiv:2604.22135](https://arxiv.org/abs/2604.22135) · [Mayama–Akita, arXiv:2605.23519](https://arxiv.org/abs/2605.23519)

## The limit

Let $C_j$ be the Catalan numbers and $b_j=C_j/(2\cdot4^j)$ for $j\ge0$. Let $R_0,R_1,\ldots$ be independent with mass $b$. Independently sample $M$ with $\Pr(M=m)=2^{-m-1}$ for $m\ge0$ and $K\ge1$ with $\Pr(K=k)=2b_k$. Let $(F,L)$ be the joint first and last ranks in one uniform avoider of size $K$. Then $D_n$ converges in distribution to
$$
D=\begin{cases}
 R_0+F,&M=0,\\
 R_0+\cdots+R_{m-1}+(m-1)+\min(L,1+R_m+F),&M=m\ge1.
\end{cases}
$$
The variables are finite almost surely, and the limiting survival tail is $\Pr(D\ge d)\sim 3/\sqrt{\pi d}$.

At a split at the maximum, the left values exceed all right values, and conditional on their sizes both sides are uniform independent avoiders. For each fixed $k$, the probability that one specified side has size $k$ tends to $C_k/4^{k+1}$. The limiting masses for both choices of side sum to one. Iteration gives joint convergence of any fixed number of steps along the larger subtree. In the limit, its side is fair at each step, and the opposite finite subtree has size distributed as $b$.

Let $F'$ and $L'$ denote first and last ranks of the larger subtree when it is present. When that subtree is on the right, the edge from the maximum to it has deficit $F'$ relative to the current size. A bounded first rank has probability tending to zero, by the first-rank count below. The other joining edge is bounded by the size of the finite subtree. So a right step with opposite size $k$ passes up $L'$ and adds $k+1$ to deficits deeper along the larger subtree.

When the larger subtree is on the left and $k>0$, the edge from the maximum to the finite right subtree gives deficit $F_k\le k$. The edge from the left to the maximum has deficit $k+L'$, and all deeper deficits are at least $k+1$. Thus the minimum is exactly $F_k$, and the last rank is $L_k$. This is the stopping event, of probability $1/4$ per step. When $k=0$ on a left step, the maximum is last and its rank becomes infinite in the limit. The minimum deficit at that step is $\min(L',1+D')$.

Group the right steps between left steps. Their summed size loss $R$ has generating function
$$
B(z)=\frac{1/2}{1-\sum_{k\ge0}C_kz^{k+1}/4^{k+1}}
     =\frac{1}{1+\sqrt{1-z}}=\sum_{j\ge0}b_j z^j.
$$
The number of empty left steps before the positive one is $M$. Applying the edge rules gives the displayed law, keeping $F$ and $L$ from the same finite subtree. For any fixed $d$, a loss of at least $d-1$ makes every jump in a remaining subtree harmless for survival at $d$. The last-rank queries in the finitely many larger subtrees can be resolved by their next left step. The probability of needing more than $h$ additional steps is at most $2^{-h}$ in the limit per query. Truncation at finite depth gives convergence of every fixed-threshold survival probability. Since the displayed random variable is proper, this also gives tightness.

## Endpoint counts and exact checks

For an avoider of size $s$, the first-rank count at $1\le f\le s$ is
$$
A_{s,f}=\frac{s-f+1}{s}\binom{s+f-2}{f-1}.
$$
Set $A_{s,f}=0$ when $s\ge1$ and $f>s$. Indeed if the right subtree at the maximum has size $r$, the first rank is $r+1$ with the left empty and $r+F_{\mathrm{left}}$ otherwise. For the bivariate count with weight $z^s u^f$, the resulting series is $zu\,C(zu)/(1-zC(zu))$. Catalan coefficient extraction gives the stated formula. The last-rank count at $l$ is $C_{l-1}C_{s-l}$. Every larger value must precede every smaller value before the last position, and the two blocks are independently avoiding.

For a finite survival count, keep first- and last-rank lower bounds in the split recursion, with $J=n-d$. For left size $a$ and right size $b$, the joining edges require last rank at least $a+1-J$ on the left and first rank at least $a+b+1-J$ on the right, when the respective subtree is nonempty. Shift the whole first-rank bound down by $b$ when the left is nonempty. The last-rank bound passes into a nonempty right subtree. Size $s\le J+1$ has no internal jump constraint. The endpoint formulas give the marginals there. The joint count subtracts the low-first-rank cases split by the size of the right subtree.

For exact limiting probabilities put $g_f=\Pr(F=f)$. In the positive-size mixed fringe, the two subtrees at the maximum have independent sizes with mass $b$. The first-rank generating function $G$ satisfies $G=B(z)(z+G)/2$. For the joint probability $\Pr(F=f,L=l)$, an empty right subtree contributes $4^{-l}A_{l-1,f}$, using $A_{0,1}=1$ and $A_{0,f}=0$ otherwise. A right subtree of size $r\ge l$ contributes
$$
\frac{C_{l-1}C_{r-l}}{2\cdot4^r}\cdot
\frac{\mathbf{1}_{f-r=1}+g_{f-r}}{2},
$$
where only $r<f$ contributes. The marginal of $L$ is $b_{l-1}$. For $H=\min(L,1+R+F)$ the exact survival formula is
$$
\Pr(H\ge h)=\Pr(L\ge h)-
\sum_{f=1}^{h-2}\Pr(F=f,L\ge h)\Pr(R\le h-2-f).
$$
This uses only finite sums because $\Pr(F=f,L\ge h)=g_f-\sum_{l<h}\Pr(F=f,L=l)$. The displayed law of $D$ now gives its survival by finite convolutions. As a separate check, write $S(d,h)=\Pr(D\ge d,L_\infty\ge h)$, where $L_\infty$ is the limiting last rank along the spine, including infinity. For $d\le1$, the value is $\big(1+\Pr(L\ge h)\big)/2$, since the first left step has an empty fringe with probability $1/2$. For $d>1$, the right-giant, nonempty left-giant, and empty left-giant transitions respectively give
$$
S(d,h)=\frac12\sum_{r\ge0} b_r S(d-r-1,h)
       +\frac14\Pr(F\ge d,L\ge h)+\frac14 S(d-1,d).
$$
The tail of the sum uses the constant boundary value. The two calculations agree for $d=1,\ldots,12$. In particular $D=1$ occurs for $M=0,R_0=0,F=1$ or $M=1,R_0=0,L=1$. These have probabilities $1/12$ and $1/16$, giving $\Pr(D\ge2)=41/48$.

The script checks every threshold and endpoint inequality against independent permutation enumeration through $n=8$. It computes six finite thresholds at $n=8,16,\ldots,2048$.

| $d$ | Exact limiting survival | Finite survival at $n=2048$, rounded |
|---:|---:|---:|
| 1 | $1$ | 1 |
| 2 | $41/48$ | 0.8539324528 |
| 3 | $1745/2304$ | 0.7569103080 |
| 4 | $76103/110592$ | 0.6874523588 |
| 5 | $1686559/2654208$ | 0.6345293632 |
| 6 | $151228187/254803968$ | 0.5924103456 |

## Tail

By Stirling's formula, $\Pr(R\ge d)\sim1/\sqrt{\pi d}$ and $\Pr(K\ge d)\sim2/\sqrt{\pi d}$. Dividing $A_{k,k-j}$ by $C_k$ bounds $\Pr(k-F_k=j)$ by $(j+1)2^{-j}$, uniformly in $k$. Hence $F$ has the same tail as $K$. Mixing the last-rank formula over $K$ gives $L$ the law of $1+R$. Also $0\le L-H\le K-F$, so $H$ has the same tail as $L$.

Tails proportional to $d^{-1/2}$ add under independent finite sums. One proof uses the cutoff $d^\alpha$ with $1/2<\alpha<1$: two summands exceeding it contribute $o(d^{-1/2})$, and with at most one such summand a sum above $d$ requires that summand to be within $O(d^\alpha)$ of $d$ or larger. Conditional on $M$, the coefficient relative to $1/\sqrt{\pi d}$ is therefore 3 for $M=0$, and $m+1$ for $M=m\ge1$. A union bound gives an $O((m+1)^{3/2})$ bound on the scaled conditional tails for $d\ge2m$, and for $d<2m$ the bound by one on the probability gives a scaled bound of order $\sqrt m$. These bounds are summable against the geometric law of $M$. Averaging the coefficients gives 3.
