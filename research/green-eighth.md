# A conditional four-cycle correction at density 1/8

This is a proof guide for the accompanying Lean files. It gives a **partial** result for [Green, Open Problems, no. 12, p. 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). It does not assert priority or resolve the unrestricted question. The rung and rectangle methods have antecedents in [Peng–Wu](https://zenodo.org/records/25032663); the quadratic test adapts the [quarter-density argument](https://itsdavis.com/solved-conjectures/results/green-12-abelian-mobius-ladder/quarter/). All terminating decimals below denote exact rationals. Numbers in parentheses refer to the equations in this guide.

**Claim.** For any finite abelian group $G$, and any $f:G\to[0,8]$ of uniform mean one,
$$
t=\mathbb E_{a,b\in G^5}\prod_{i\in\mathbb Z/5}\prod_{d=-1}^1 f(a_i+b_{i+d})\ \ge 1.
$$
Taking $f=N1_A/m$, with $N=|G|\le 8m$ and $m=|A|$, and shifting the $b$ indices by one, gives $m^{15}\le N^5 L$, counting labelled tuples with the three required offsets $0,1,2$ and allowing repetitions.

The key is to couple two estimates that might otherwise leave a gap. An improvement in a local four-cycle lower bound detects a cubic Fourier moment $Y$. If this moment is too small, a different statistic $e$ must be large, and this decreases the negative spectral cost.

## 1. Statistics and the conditional four-cycle bound

Use uniform measure $\mu$ on $G$, $W(a,b)=f(a+b)$ and the probability measure $\pi=W\mu^2$. On $L^2(\pi)$ let $T$ have kernel $T((a,b),(c,d))=W(a,d)W(c,b)$. The notation $T^j(i,i)$ below refers to the kernel with respect to $\pi$, so traces integrate the diagonal against $\pi$. The Lean matrices absorb square roots of point masses. The expanded trace is $t=\operatorname{tr}T^5$. Put $h=T1$, $D=\operatorname{diag}(h)$, $m_j=\mathbb E_\pi h^j$.

Write $\widehat f(j)=s_j\alpha_j$ with $s_j\ge0$, $|\alpha_j|=1$, using the conjugate character in the transform. Let $u_0=0$ and $u_j=s_j$ otherwise. All frequency sums are unnormalized. Define
$$
x=\sum u_i^4,\quad P_i=\sum_j u_j^2 u_{j-i}^2,\quad
Y=\sum_i u_i^2P_i,\quad e=\sum_i u_i^4(x-P_i).
$$
Parseval gives $\sum u_i^2\le7$ and $m_1=1+x$ by the four-cycle expansion. Also $0\le P_i\le x$, so $0\le e\le x^2$.

For a fixed rung $i=(a,b)$ put $q(d)=W(a,d)/N$. Changing variables $c=r+a-b$ in the law $W(c,b)\mu(c)$ gives the same law $q(r)$. The local kernel $F(r,d)=f(r+d+a-b)$ is symmetric. With all local integrals taken under $q$, set $p=F1$, $k=\mathbb E p^2$, $v=Fp$ and $H=F^2$ (kernel composition). Then $\mathbb E p=h(i)$ and $h(i)^2\le k\le8h(i)$. Expanding the two squares, writing $h=h(i)$ temporarily, gives
$$
\begin{aligned}
 T^3(i,i)-k(2k-h^2)
 &=\mathbb E_{r,d}\left(H(r,d)-p(r)p(d)+\tfrac h2(p(r)+p(d))-k\right)^2\\
 &\quad+2\mathbb E_r\left(v(r)-k-\tfrac h2(p(r)-h)\right)^2\ \ge0 .
\end{aligned}\tag{1}
$$
Indeed $T^3(i,i)=\mathbb E_{r,d}H(r,d)^2$. The improvement over $h^4$ is at least $3h^2(k-h^2)$. For $g(d)=\mathbb E_z f(z)f(z+d)$ we have $p(d)=g(d-b)$, whence
$$
\mathbb E_\pi k=\mathbb E_d g(d)^3=1+3x+Y.\tag{2}
$$
Here the nonconstant Fourier coefficients of $g$ are $u_i^2$ and the constant is one. No restriction on torsion is involved.

## 2. A joint lower bound

Rectangle positivity gives $S=T+D/3\succeq0$. For a real function on a rectangle weighted by all four $W$ factors, write $M,O,R,C$ for the integrals of the square at a corner, the opposite-corner product and the two same-row or same-column products, respectively. Then $M=\langle v,Dv\rangle$, $O=\langle v,Tv\rangle$. Conditioning on the rows and integrating the columns gives $R\ge |O|$ by the two-squares inequality; similarly $C\ge |O|$. The square of the alternating sum of the four values gives $M+O\ge R+C$, hence $M+3O\ge0$.

Set $J=T^2-DT/6$. Two applications of positivity, to $J1-b1$ and $h-a1$, and $S1=4h/3$, give, for $a=8/7,\ b=27/25$,
$$
\operatorname{tr}J^*SJ\ge
\frac{64ab}{9}m_2-\frac{4b}{3}m_3-
\left(\frac{32ba^2}{9}+\frac{4b^2}{3}\right)m_1.
$$
Expanding the left side cyclically, using $\operatorname{tr}DTDT^2\le\operatorname{tr}D^2T^3$ by the arithmetic–geometric mean inequality and $T^2(i,i)\le64 h(i)$, gives
$$
t\ge \operatorname{tr}J^*SJ+\tfrac1{12}\mathbb E_\pi h^2 k(2k-h^2)-\tfrac{16}{27}m_4.
$$
The following polynomial inequality holds for every $h\ge0,\ h^2\le k\le8h$:
$$
P(h)+h^2 k(2k-h^2)/12-.4k\ge0,\qquad
P(h)=\tfrac{1536}{175}h^2-\tfrac{36}{25}h^3-\tfrac{16}{27}h^4-11.02h+4.631 .
$$
For an exact certificate, on $[0,.4]$ use $P(h)-3.2h\ge0$; on $[.4,9/8]$ complete the square in $k$ and use $h^2P(h)-(h^4+24/5)^2/96\ge0$; above $9/8$ the minimum over $k\ge h^2$ is at $h^2$ so use $P(h)+h^6/12-.4h^2\ge0$. All three univariate checks use nonnegative coefficients in the basis $(h-l)^i(r-h)^{d-i}$ on each bounded interval $[l,r]$, of the appropriate degree $d$, with additional splits at $.9,1.2,1.5$, and a shifted monomial expansion beyond $1.5$. The exact coefficient lists are in **EightSupport.lean**.

Substituting (2), the $m_2,m_3,m_4$ terms cancel. Rounding the constant and the coefficient of $x$ down by $71/245000$ each yields
$$
t\ge .218+5.649 x + .4 Y .\tag{3}
$$

## 3. Why a shortfall forces a Fourier deficit

Assume towards contradiction $t<1$. By (3), $x\le .139$. Since $u_0=0$ and $u$ is even, the terms $j=0,i$ in
$2(x-P_i)=\sum_j(u_j^2-u_{j-i}^2)^2$ imply $x-P_i\ge u_i^4$ (the zero case is immediate). For $a=u_i^2,\ b=P_i$,
$$
a b\ \ge\ 12a^2x-44a^2(x-b).
$$
For $12a\le1$ this follows from $ab\ge12a^2b$. Otherwise the difference is at least $a(44a^3-a^2-12xa+x)$ by $x-b\ge a^2$. The cubic is minimized in $x$ at $.139$; there it equals $44a d^2+9.56d^2-.0072d+.000472$ with $d=a-.12$, nonnegative by the discriminant. Summing and using (3) gives the necessary condition
$$
Y\ge 12x^2-44e,\qquad
.218+5.649x+.4(12x^2-44e)\le1.\tag{4}
$$

## 4. Negative spectrum and the cost bound

We recall the Fourier Gram step used in the previous density bounds. Let $b_{ij}(a,b)=\chi_i(a)\overline{\chi_j(b)}$ and $q_{ij}=(\alpha_i b_{ij}-\alpha_j b_{ji})/\sqrt2$ for unordered pairs, ordering zero first. Let $U$ have columns $\sqrt{s_i s_j}\,q_{ij}$ in $L^2(\pi)$. Expanding $T$ by Fourier inversion and taking the difference of the symmetric and antisymmetric squares gives $-T\preceq UU^*$. The largest eigenvalue of $T$ is at least $1+x$; by the Rayleigh bound and scalar Jensen the negative fifth-power cost $\nu$ is at most $\operatorname{tr}(U^*U)^5$. Partition $U^*U$ into the diagonal blocks $A,Q$ (pairs involving zero and all other pairs) and the cross block $B$. With $a,b,c$ their respective Schatten-5 sizes in order $A,B,Q$, the closed block-word expansion and trace Hölder give
$$
t\ge(1+x)^5-\nu,\qquad
\nu\le a^5+c^5+5b^2(a+c)(a^2+c^2+b^2).\tag{5}
$$
The bounds needed here are
$$
6^6 a^5\le5^5 x,\qquad
4\cdot27^9 b^{20}\le4^9 7^3 x^9 e,\qquad
c^5\le 4.06\,x^{5/2}/(3\sqrt3)+334 x(x^2-e).\tag{6}
$$

For the first, $A$ has diagonal $u_i(1-u_i)$; maximize $u(1-u)^5$. For the second, different rows have disjoint supports by frequency sum. The cross entry for $i=j+k$ includes the cancellation $(u_j-u_k)(1+\bar\alpha_i\alpha_j\alpha_k)/2$. Its row squared norm is therefore at most $u_i\min(4x/27,(x-P_i)/4)$ by summing $u_j u_k(u_j-u_k)^2$ over unordered pairs. Use $rs(r-s)^2\le(4/27)(r^4+s^4)$ and $rs(r-s)^2\le (r^2-s^2)^2/4$. Raising the row bounds to $5/2$ and applying Hölder with exponents $4/3,4$ yields (6).

For the last inequality write $Q=D_0+R$, where $D_0$ has entries $\lambda_{ij}=u_i u_j$ on distinct nonzero pairs. Product-law orthonormality gives $-7D_0\preceq R\preceq7D_0$. Put $S_0=\operatorname{tr}D_0^3R^2$. Projecting each centered Gram row onto ordered characters, then using the weighted variance identity on unordered pairs, gives, for $F_i=\widehat{f-1}(i)$,
$$
S_0\le\tfrac12\sum_k u_k^2\sum_{i<j}u_i^4u_j^4
 |\bar\alpha_i F_{i-k}-\bar\alpha_j F_{j-k}|^2
 \le\tfrac12 x(x^2-e).
$$
Indeed only columns $(k,l)$ with $i+j=k+l$ contribute. The two ordered projections have equal magnitudes by even conjugacy; their antisymmetric combination costs at most the sum of their squared magnitudes weighted by $u_k^2,u_l^2$ by Cauchy and $2u_k u_l\le u_k^2+u_l^2$. The variance formula then drops a nonnegative squared mean.

The $j$-letter perturbation costs for $2\le j\le 5$ are bounded per cyclic word by $7^{j-2} S_0$. This follows by diagonalizing $R$, using $|\rho|\le7\langle v,D_0v\rangle$ on a unit eigenvector, then scalar moment comparison for $D_0$ against $v$. For the two mixed word patterns pair terms using $s^2t+st^2\le s^3+t^3$ on nonnegative eigenvalue magnitudes in the $D_0$ or $R$ eigenbasis. The terms of orders zero and one cost at most $(1+5\max u_i)\operatorname{tr}D_0^5$, with $\max u_i\le.612$ and $\operatorname{tr}D_0^5\le x^{5/2}/(3\sqrt3)$ by $2u_i u_j\le u_i^2+u_j^2$ and maximizing $s(x-s^2)$. The coefficient is $(10+10\cdot7+5\cdot7^2+7^3)/2=334$. These steps are proved in **TraceMix**, **Projection**, **QConnect**, **Cross**, **CrossPower**, **Block** and their imports.

## 5. Closing the gap

If $x=0$ then (6) suffices. Otherwise let $v=(e/x^2)^{1/10}\in[0,1]$ and divide all three sizes $a,b,c$ by $x^{1/5}$, writing the scaled sizes as $\alpha,\beta,\gamma$. By (6),
$$
\alpha\le .583,\qquad \beta^2\le Bv,\qquad
\gamma^5\le .041+334(x^2-e)\le C^5.
$$
Here take $(B,C,M)=(.0672,1.4,1.58)$ for $x\le .13$, and $(.0704,1.39,1.64)$ otherwise. Check $4^8 7^3 x^7\le27^9B^{10}$ at each upper endpoint. The last bound on $\gamma$ follows for $x\le1/8$ from $e\ge0$ and otherwise from (4) and the secant for $x^2$ on each interval. Since $5B(.583+C)(.583^2+C^2+B)\le M$, (5) gives
$$
\nu/x\le .583^5+.041+334(x^2-e)+Mv\le5+10x+10x^2.\tag{7}
$$
To verify the last step, use $v^{10}\ge10r^9 v-9r^{10}$. For $x\le1/8$, use $10x\ge80x^2$ and maximize $(244-334v^{10})x^2$ at zero or $1/64$ in the variable $x^2$. In the second case use $r=.68$. On $[1/8,.13]$ use $r=.74$ and $e\ge v^{10}/64$ to obtain $Mv\le1.053+152e$. On $[.13,.139]$ use $r=.76$ and $e\ge.13^2 v^{10}$ to obtain $Mv\le1.125+115e$. In each of these last two cases insert $e\ge (5.649x+4.8x^2-.782)/17.6$ from (4). The resulting lower bound for the right side minus the left side in (7) is a concave quadratic positive at each endpoint. These arithmetic checks are in **EightSmall**. Now (5) and (7) imply $t\ge1$, a contradiction.

The actual Lean theorem states a weak inequality. The separate strict singleton example is a check of nontriviality, not a classification of equality cases.

