# A conditional four-cycle correction at density 16/129

This is a proof guide for the accompanying Lean files. It gives a **partial** result for [Green, Open Problems, no. 12, p. 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). It does not assert priority or resolve the unrestricted question. The rung and rectangle methods have antecedents in [Peng–Wu](https://zenodo.org/records/25032663); the quadratic test adapts the [quarter-density argument](https://itsdavis.com/solved-conjectures/results/green-12-abelian-mobius-ladder/quarter/). All terminating decimals below denote exact rationals. Numbers in parentheses refer to the equations in this guide.

**Claim.** For any finite abelian group $G$, and any $f:G\to[0,129/16]$ of uniform mean one,
$$
t=\mathbb E_{a,b\in G^5}\prod_{i\in\mathbb Z/5}\prod_{d=-1}^1 f(a_i+b_{i+d})\ \ge 1.
$$
Taking $f=N1_A/m$, with $N=|G|\le 129m/16$ and $m=|A|$, and shifting the $b$ indices by one, gives $m^{15}\le N^5 L$, counting labelled tuples with the three required offsets $0,1,2$ and allowing repetitions.

The key is to couple two estimates that might otherwise leave a gap. An improvement in a local four-cycle lower bound detects a cubic Fourier moment $Y$. If this moment is too small, a different statistic $e$ must be large, and this decreases the negative spectral cost.

## 1. Statistics and the conditional four-cycle bound

Use uniform measure $\mu$ on $G$, $W(a,b)=f(a+b)$ and the probability measure $\pi=W\mu^2$. On $L^2(\pi)$ let $T$ have kernel $T((a,b),(c,d))=W(a,d)W(c,b)$. The notation $T^j(i,i)$ below refers to the kernel with respect to $\pi$, so traces integrate the diagonal against $\pi$. The Lean matrices absorb square roots of point masses. The expanded trace is $t=\operatorname{tr}T^5$. Put $h=T1$, $D=\operatorname{diag}(h)$, $m_j=\mathbb E_\pi h^j$.

Write $\widehat f(j)=s_j\alpha_j$ with $s_j\ge0$, $|\alpha_j|=1$, using the conjugate character in the transform. Let $u_0=0$ and $u_j=s_j$ otherwise. All frequency sums are unnormalized. Define
$$
x=\sum u_i^4,\quad P_i=\sum_j u_j^2 u_{j-i}^2,\quad
Y=\sum_i u_i^2P_i,\quad e=\sum_i u_i^4(x-P_i).
$$
Parseval gives $\sum u_i^2\le113/16$ and $m_1=1+x$ by the four-cycle expansion. Also $0\le P_i\le x$, so $0\le e\le x^2$.

For a fixed rung $i=(a,b)$ put $q(d)=W(a,d)/N$. Changing variables $c=r+a-b$ in the law $W(c,b)\mu(c)$ gives the same law $q(r)$. The local kernel $F(r,d)=f(r+d+a-b)$ is symmetric. With all local integrals taken under $q$, set $p=F1$, $k=\mathbb E p^2$, $v=Fp$ and $H=F^2$ (kernel composition). Then $\mathbb E p=h(i)$ and $h(i)^2\le k\le(129/16)h(i)$. Expanding the two squares, writing $h=h(i)$ temporarily, gives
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

Set $J=T^2-DT/6$. Two applications of positivity, to $J1-b1$ and $h-a1$, and $S1=4h/3$, give, for $a=23/20,\ b=109/100$,
$$
\operatorname{tr}J^*SJ\ge
\frac{64ab}{9}m_2-\frac{4b}{3}m_3-
\left(\frac{32ba^2}{9}+\frac{4b^2}{3}\right)m_1.
$$
Expanding the left side cyclically, using $\operatorname{tr}DTDT^2\le\operatorname{tr}D^2T^3$ by the arithmetic–geometric mean inequality and $T^2(i,i)\le(129/16)^2 h(i)$, gives
$$
t\ge \operatorname{tr}J^*SJ+\tfrac1{12}\mathbb E_\pi h^2 k(2k-h^2)-\tfrac{1849}{3072}m_4.
$$
The following polynomial inequality holds for every $h\ge0,\ h^2\le k\le(129/16)h$:
$$
P(h)+h^2 k(2k-h^2)/12-.41k\ge0,\qquad
P(h)=\tfrac{10028}{1125}h^2-\tfrac{109}{75}h^3-\tfrac{1849}{3072}h^4-11.23h+4.7414 .
$$
For an exact certificate, on $[0,.42]$ use $P(h)-.41(129/16)h\ge0$; on $[.42,23/20]$ complete the square in $k$ and use $h^2P(h)-(h^4+123/25)^2/96\ge0$; above $23/20$ the minimum over $k\ge h^2$ is at $h^2$ so use $P(h)+h^6/12-.41h^2\ge0$. All three univariate checks use nonnegative coefficients in the basis $(h-l)^i(r-h)^{d-i}$ on each bounded interval $[l,r]$, of the appropriate degree $d$, with additional splits at $.9,1.21,1.5$, and a shifted monomial expansion beyond $1.5$. The exact coefficient lists are in **CoreSupport.lean**.

Substituting (2), the $m_2,m_3,m_4$ terms cancel. Rounding the constant and the coefficient of $x$ down yields
$$
t\ge .189+5.75 x + .41 Y .\tag{3}
$$

## 3. The zero-excluded deficit and a higher moment

Assume towards contradiction $t<1$. By (3), $x\le .1411$. Since $u_0=0$ and $u$ is even, the terms $j=0,i$ in $2(x-P_i)=\sum_j(u_j^2-u_{j-i}^2)^2$ imply $x-P_i\ge u_i^4$ (the zero case is immediate). Thus
$$
z=\sum_i u_i^8,\qquad r=e-z,\qquad 0\le r\le e\le x^2 .
$$
The term $z$ will be absent from the cross-block cost. It cannot be too small unless $Y$ is large, since for any $\tau\ge0$ and any $p\in\mathbb R$,
$$
3\tau^2(x^2-e)-2\tau^3Y\le (x-2p)(e-r)+p^2x .\tag{4}
$$
To see this, let $a=u_i^2$, $b=P_i$. Then $a(a+2\tau)(a-\tau)^2\ge0$ gives
$(3\tau^2 a^2-2\tau^3a)b\le a^4 b$. Since $b\le x-a^2$ and $a^2(a^2-p)^2\ge0$, the latter is at most $(x-2p)a^4+p^2a^2$. Sum over $i$. This is **G12.Deficit.core_tangent** in **PeakCore.lean**. A related nonlinear inequality $x(x^2-e)^3\le Y^2 z(x^2-z)$ is also proved there, but the proof here uses only (4).

## 4. Negative spectrum and the cost bound

We recall the Fourier Gram step used in the previous density bounds. Let $b_{ij}(a,b)=\chi_i(a)\overline{\chi_j(b)}$ and $q_{ij}=(\alpha_i b_{ij}-\alpha_j b_{ji})/\sqrt2$ for unordered pairs, choosing arbitrary phases at zeros and ordering zero first. Let $U$ have columns $\sqrt{s_i s_j}\,q_{ij}$ in $L^2(\pi)$. Expanding $T$ by Fourier inversion and taking the difference of the symmetric and antisymmetric squares gives $-T\preceq UU^*$. The largest eigenvalue of $T$ is at least $1+x$; by the Rayleigh bound and scalar Jensen the negative fifth-power cost $\nu$ is at most $\operatorname{tr}(U^*U)^5$. Partition $U^*U$ into the diagonal blocks $A,Q$ (pairs involving zero and all other pairs) and the cross block $B$. With $a,b,c$ their respective Schatten-5 sizes in order $A,B,Q$, the closed block-word expansion and trace Hölder give
$$
t\ge(1+x)^5-\nu,\qquad
\nu\le a^5+c^5+5b^2(a+c)(a^2+c^2+b^2).\tag{5}
$$
The bounds needed here are
$$
6^6 a^5\le5^5 x,\qquad
4\cdot27^9 b^{20}\le4^9 (113/16)^3 x^9 r,\qquad
c^5\le 4.07\,x^{5/2}/(3\sqrt3)+341.15 x(x^2-e).\tag{6}
$$

For the first, $A$ has diagonal $u_i(1-u_i)$; maximize $u(1-u)^5$. For the second, different rows have disjoint supports by frequency sum. Up to the ordering sign, the cross entry for $i=j+k$ includes the cancellation $(u_j-u_k)(1+\bar\alpha_i\alpha_j\alpha_k)/2$. Its row squared norm is therefore at most $u_i\min(4x/27,(x-P_i-u_i^4)/4)$ by summing $u_j u_k(u_j-u_k)^2$ over unordered pairs. Use $rs(r-s)^2\le(4/27)(r^4+s^4)$ and $rs(r-s)^2\le (r^2-s^2)^2/4$. In the latter ordered sum the terms $j=0,i$ each contribute $u_i^4/4$ to the upper bound but zero to the original sum; removing them gives the extra subtraction inside $(x-P_i-u_i^4)/4$. Raising the row bounds to $5/2$ and applying Hölder with exponents $4/3,4$ yields (6).

For the last inequality write $Q=D_0+R$, where $D_0$ has entries $\lambda_{ij}=u_i u_j$ on distinct nonzero pairs. Product-law orthonormality gives $-KD_0\preceq R\preceq KD_0$ for $K=113/16$. Put $S_0=\operatorname{tr}D_0^3R^2$. Projecting each centered Gram row onto ordered characters, then using the weighted variance identity on unordered pairs, gives, for $F_i=\widehat{f-1}(i)$,
$$
S_0\le\tfrac12\sum_k u_k^2\sum_{i<j}u_i^4u_j^4
 |\bar\alpha_i F_{i-k}-\bar\alpha_j F_{j-k}|^2
 \le\tfrac12 x(x^2-e).
$$
Indeed only columns $(k,l)$ with $i+j=k+l$ contribute. The two ordered projections have equal magnitudes by even conjugacy; their antisymmetric combination costs at most the sum of their squared magnitudes weighted by $u_k^2,u_l^2$ by Cauchy and $2u_k u_l\le u_k^2+u_l^2$. The variance formula then drops a nonnegative squared mean.

The $j$-letter perturbation costs for $2\le j\le 5$ are bounded per cyclic word by $K^{j-2} S_0$. This follows by diagonalizing $R$, using $|\rho|\le K\langle v,D_0v\rangle$ on a unit eigenvector, then scalar moment comparison for $D_0$ against $v$. For the two mixed word patterns pair terms using $s^2t+st^2\le s^3+t^3$ on nonnegative eigenvalue magnitudes in the $D_0$ or $R$ eigenbasis. The terms of orders zero and one cost at most $(1+5\max u_i)\operatorname{tr}D_0^5$, with $\max u_i\le.614$ and $\operatorname{tr}D_0^5\le x^{5/2}/(3\sqrt3)$ by $2u_i u_j\le u_i^2+u_j^2$ and maximizing $s(x-s^2)$. The coefficient is $(10+10K+5K^2+K^3)/2=341.1446533203125<341.15$. These steps are proved in **TraceMix**, **Projection**, **QConnect**, **Cross**, **CrossPower**, **PeakCross**, **Block** and their imports.

## 5. Six rational certificates

If $x=0$, (6) suffices. Otherwise let $v=(r/x^2)^{1/10}\in[0,1]$ and divide all three sizes $a,b,c$ by $x^{1/5}$, writing the scaled sizes as $\alpha,\beta,\gamma$. For $A_0=.583$ and $L=341.15$, (6) and the following table give
$$
\alpha\le A_0,\qquad \beta^2\le Bv,\qquad \gamma^5\le .042+L(x^2-e)\le C^5.
$$
Because $5B(A_0+C)(A_0^2+C^2+B)\le M$, it suffices to verify
$$
\nu/x\le A_0^5+.042+L(x^2-e)+Mv\le5+10x+10x^2 .\tag{7}
$$

| Interval for $x$ | $B$ | $C$ | $M$ | $\tau$ in (4) | Tangency point $w$ for $v^{10}$ |
| --- | --- | --- | --- | --- | --- |
| $[0,.120]$ | .0637 | 1.378 | 1.439 | not needed | .680 |
| $[.120,.125]$ | .0655 | 1.392 | 1.516 | .080 | .697 |
| $[.125,.129]$ | .0670 | 1.399 | 1.570 | .090 | .695 |
| $[.129,.133]$ | .0684 | 1.401 | 1.609 | .099 | .694 |
| $[.133,.137]$ | .0698 | 1.398 | 1.635 | .112 | .694 |
| $[.137,.1411]$ | .0713 | 1.384 | 1.632 | .130 | .695 |

Check $4^8K^3x^7\le27^9B^{10}$ at each upper endpoint. The diagonal term after division by $x$ is bounded by $4.07(.1411)^{3/2}/(3\sqrt3)<.042$. The remaining scalar checks use the tangent
$v^{10}\ge 10w^9v-9w^{10}$.

* For $x\le.120$, $e\ge r=x^2v^{10}$. Bound $10x$ below by $(250/3)x^2$. The possible excess from the $x^2$ terms is at most the greater of zero and $(L-10-250/3-Lv^{10})(.120)^2$. In the second case use the stated tangent. For the upper bound on $\gamma$ only $e\ge0$ is needed.
* On each remaining interval $[\ell,u]$, use $Y\le(.811-5.75x)/.41=:Y_0$ from (3) and set $p=.01$ in (4). Since $e-r\ge0$, this gives
$$
e\ge E(x)+Dr,\qquad
E(x)=\frac{3\tau^2x^2-2\tau^3Y_0-p^2x}{u-2p+3\tau^2},\quad
D=\frac{u-2p}{u-2p+3\tau^2}.
$$
The upper bound on $\gamma^5$ follows by checking $.042+L(x^2-E(x))$ at both endpoints since it is convex. For the last inequality in (7), each row satisfies $10LD\ell^2w^9\ge M$, so $LDr\ge LD\ell^2 v^{10}\ge Mv^{10}/(10 w^9)\ge Mv-\tfrac9{10}Mw$; the remaining lower bound on the right side minus the left side is the concave quadratic
$$
5-A_0^5-.042+10x-(L-10)x^2+LE(x)-\tfrac9{10}Mw.
$$
It is positive at both endpoints in every row.

All table and tangent checks are exact inequalities in **CoreBands.lean**. By (5) and (7) we have $t\ge1$, contrary to the assumption. The formal theorem only claims the weak inequality; it does not classify equality cases.

