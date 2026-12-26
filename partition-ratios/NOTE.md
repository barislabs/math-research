# Two partition ratios in Convention A

Directed by Baris Ari · BarisLabs. Proof and code by Codex GPT-6.2 Sol, with coordination and review by GPT-6.3 Astra.

Here $P$ and $Q$ count partitions of $n$ in the respective classes. Let the superscript describe the upper parts and the subscript the lower parts under strict separation. The symbols $\mathrm{o},\mathrm{e},\mathrm{d},\mathrm{u}$ mean odd, even, distinct and unrestricted, respectively. The upper block can be empty. The lower block is nonempty except when it is even unrestricted. Parts equal to 1 are allowed in $P$ and forbidden in $Q$. The ratios are from Remark 10.6 of Alanazi–Kalita–Mahanta–Saikia. [arXiv:2611.38934](https://arxiv.org/abs/2611.38934)

Set $t=\pi/\sqrt{12n}$. The equivalents are

| Ratio | Parity of $n$ | Equivalent |
|---|---|---:|
| $P^{\mathrm{ed}}_{\mathrm{ou}}/P^{\mathrm{ou}}_{\mathrm{ed}}$ | Both | $\sqrt{\pi}/(2t^{3/2})$ |
| $Q^{\mathrm{od}}_{\mathrm{eu}}/Q^{\mathrm{eu}}_{\mathrm{od}}$ | Even | $\sqrt{\pi}/(32t^{5/2})$ |
| $Q^{\mathrm{od}}_{\mathrm{eu}}/Q^{\mathrm{eu}}_{\mathrm{od}}$ | Odd | $\sqrt{\pi}/(8t^{3/2})$ |

Equivalently the constants multiplying $n^{3/4},n^{5/4},n^{3/4}$ in the three rows are approximately $1.026138698$, $0.070717489$, and $0.256534675$.

## Numerators from published asymptotics

Put $X=\exp(\pi\sqrt{n/3})$. The numerator estimates are those of Bringmann, Craig and Nazaroglu, Theorem 1.1, equations (1.7) and (1.2) respectively, and footnote 1, with both pure blocks allowed in the published convention. For $P$, remove the pure distinct even partitions. Their number is bounded by $p(n/2)=O(X/n)$ on even inputs, and is zero on odd inputs. For $Q$, a part equal to 1 can occur only in a pure distinct odd partition. The number of distinct odd partitions containing 1 is exponentially smaller, since the logarithm of the distinct odd product at $e^{-t}$ is $\pi^2/(24t)+O(1)$. The Convention A numerators thus satisfy, on both parities,
$$
N_P(n)\sim\frac{X}{4\sqrt{2n}},\qquad
N_Q(n)\sim\frac{X}{4\sqrt{2}\,3^{1/4}n^{3/4}}.
$$
[Bringmann–Craig–Nazaroglu, arXiv:2403.00635](https://arxiv.org/pdf/2403.00635#page=2)

## Largest lower part in the denominators

Let $U(q)$ be the unrestricted product for the upper parity, either $O(q)=\prod_{j \mathrm{odd}}(1-q^j)^{-1}$ in $P$, or $E(q)=\prod_{j \mathrm{even},\,j>0}(1-q^j)^{-1}$ in $Q$. For largest lower part $k$, the contribution is
$$
U(q)q^k
\prod_{\substack{j<k\\j \mathrm{of lower parity}\\j \mathrm{allowed}}}(1+q^j)
\prod_{\substack{j\le k\\j \mathrm{of upper parity}}}(1-q^j).
$$
The polynomial forces $k$, allows the smaller distinct lower parts, and truncates the upper product to parts above $k$. The formula includes empty-upper terms. Their total coefficient is at most the number of even or odd distinct partitions, respectively, and is exponentially smaller than $X$ times any fixed power of $n^{-1}$. There is no empty-lower term in either denominator.

For $P$, the first cut $k=2$ has factor $q^2(1-q)$, leading with $t$. The next cut $k=4$ already has two upper factors. For $Q$, project the lower polynomial onto its odd or even total, since the even upper product preserves parity. Cut $k=3$ contributes $q^3(1-q^2)$ on odd inputs and is absent on even inputs. Cut $k=5$ contributes $q^8(1-q^2)(1-q^4)$ on even inputs **and** $q^5(1-q^2)(1-q^4)$ on odd inputs. Thus the $k=5$ odd-cut contribution is of order $8t^2$ in the saddle multiplier, following the $2t$ leading cut. This comparison is between cuts. It leaves the higher-order corrections within the $k=3$ integral separate. The next possible cut $k=7$ has three upper factors.

## Coefficient transfer

Write $A=\pi^2/12$ and $\rho=e^{-t}$ with $t=\sqrt{A/n}$. For the large-$k$ remainder, pair each lower factor $1+\rho^j$ with the upper factor $1-\rho^{j-1}$. Each pair is at most one, and for fixed $j$ is $O(t)$. All cuts above a sufficiently large fixed threshold contain at least six fixed pairs. The real sum of those remaining terms is bounded by $U(\rho)O(t^5)$, using $\sum_{k\ge1}\rho^k=O(t^{-1})$. The same bound holds after parity projection, since the actual cut terms, before dividing out $U$, have nonnegative coefficients. Positivity therefore bounds this remainder over the full coefficient circle. After Cauchy integration it is $o(\rho^{-n}U(\rho)t^{7/2})$, even for the leading even denominator of $Q$.

For each of the finitely many retained cuts the unrestricted upper product contains the common block of indices $j\in[1/t,2/t]$ of its parity. Its modulus relative to its value at $\rho$ is bounded by
$$
\exp\!\left(-c\sum_j\sin^2(j\theta/2)\right)
$$
on $q=\rho e^{i\theta}$. For the even block there are two saddle neighbourhoods, centred at $0$ and $\pi$. For the odd block there is one, centred at $0$. To see the bounds, use small angles for distance $\delta\le c_0t$ from a saddle. The sum is at least $c_1\delta^2/t^3$. Near $\pi$ for odd $j$, the small-angle summands are instead bounded below by a positive constant. For the intermediate band $c_0t\le\operatorname{dist}(\theta,\pi\mathbb{Z})\le Ct$, a Riemann sum on $[1,2]$ gives a positive lower bound times $1/t$, uniformly on the compact rescaled band. Farther away the geometric progression for $\sum_j e^{ij\theta}$ has modulus at most $1/|\sin\theta|$. Taking $C$ large bounds it by less than half the number of indices. This supplies exponential damping outside the saddle neighbourhoods.

For the central calculation, $\log U$ at $\rho$ gives an independent geometric occupation number for each allowed part. Summing their weighted moments gives a mean $A/t^2+O(t^{-1})$, variance $2A/t^3+O(t^{-2})$, and sum of third absolute centred moments $O(t^{-4})$. For example the leading mean is $(2t^2)^{-1}\int_0^\infty x/(e^x-1)\,dx=A/t^2$, and integration by parts gives the variance integral. On the $t^{3/2}$ angular scale the third-moment remainder tends to zero. The saddle at zero contributes $\rho^{-n}U(\rho)t^{3/2}/\sqrt{4\pi A}$ before the fixed-cut multiplier. A fixed product of $j_0$ truncated factors $1-q^j$ contributes the corresponding power $t^{j_0}$ on bounded rescaled angles, and has magnitude $O(t^{j_0})$ in the whole $O(t)$ saddle neighbourhood. The common block bound then controls the tails of the rescaled Gaussian integrals. At $\pi$ for $E$, coefficient extraction contributes $(-1)^n$, cancelled by the sign $(-1)^n$ of the projected polynomial. Thus the two saddle contributions add.

The classical partition product estimates give $O(\rho)\sim 2^{-1/2}e^{A/t}$ and $E(\rho)\sim\sqrt{t/\pi}\,e^{A/t}$. They follow from the Euler product estimate $(e^{-t};e^{-t})_\infty\sim\sqrt{2\pi/t}\,e^{-A'/t}$ with $A'=\pi^2/6$, applied at $t$ and $2t$. Substituting in the saddle calculation, the three denominators, in the order of the table, are equivalent to
$$
t\,\frac{X}{4\,3^{1/4}n^{3/4}},\qquad
8t^2\,\frac{X}{2\sqrt{3}\,n},\qquad
2t\,\frac{X}{2\sqrt{3}\,n}.
$$
Dividing the published numerator equivalents by these expressions yields the stated ratios.

## Exact checks

The accompanying script sweeps the cut with truncated integer generating functions. It verifies all four coefficient series by independent enumeration through $n=20$ and computes the exact coefficients through $n=1300$. At $n=400$ the two ratios are approximately $89.390426605$ and $154.946801183$. The full check prints the values scaled by the parity-dependent powers in the table.
