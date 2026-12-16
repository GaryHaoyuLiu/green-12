# Symmetric Fourier trials and a conditional four-cycle bound at density 3/25

This is a proof guide for the accompanying Lean files. It gives a **partial** result for [Green, Open Problems, no. 12, p. 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). It does not assert priority or resolve the unrestricted question. The rung and rectangle methods have antecedents in [Peng–Wu](https://zenodo.org/records/25032663); the quadratic test adapts the [quarter-density argument](https://itsdavis.com/solved-conjectures/results/green-12-abelian-mobius-ladder/quarter/). All terminating decimals below denote exact rationals. Numbers in parentheses refer to the equations in this guide.

**Claim.** For any finite abelian group $G$, and any $f:G\to[0,25/3]$ of uniform mean one,
$$
t=\mathbb E_{a,b\in G^5}\prod_{i\in\mathbb Z/5}\prod_{d=-1}^1 f(a_i+b_{i+d})\ \ge 1.
$$
Taking $f=N1_A/m$, with $N=|G|\le 25m/3$ and $m=|A|$, and shifting the $b$ indices by one, gives $m^{15}\le N^5 L$, counting labelled tuples with the three required offsets $0,1,2$ and allowing repetitions.

The key is to couple two estimates that might otherwise leave a gap. A local four-cycle lower bound detects a cubic Fourier moment $Y$. A mixed overlap estimate charges the off-diagonal spectral interaction simultaneously to that same moment and to a zero-excluded deficit. In addition, a trial vector in each Fourier momentum supplies a positive contribution that offsets part of that cost.

## 1. Statistics and the conditional four-cycle bound

Use uniform measure $\mu$ on $G$, $W(a,b)=f(a+b)$ and the probability measure $\pi=W\mu^2$. On $L^2(\pi)$ let $T$ have kernel $T((a,b),(c,d))=W(a,d)W(c,b)$. The notation $T^j(i,i)$ below refers to the kernel with respect to $\pi$, so traces integrate the diagonal against $\pi$. The Lean matrices absorb square roots of point masses. The expanded trace is $t=\operatorname{tr}T^5$. Put $h=T1$, $D=\operatorname{diag}(h)$, $m_j=\mathbb E_\pi h^j$.

Write $\widehat f(j)=s_j\alpha_j$ with $s_j\ge0$, $|\alpha_j|=1$, using the conjugate character in the transform. Set the phase to one at vanishing coefficients. Let $u_0=0$ and $u_j=s_j$ otherwise. All frequency sums are unnormalized. Define
$$
x=\sum u_i^4,\quad P_i=\sum_j u_j^2 u_{j-i}^2,\quad
Y=\sum_i u_i^2P_i,\quad e=\sum_i u_i^4(x-P_i).
$$
Parseval gives $\sum u_i^2\le22/3$ and $m_1=1+x$ by the four-cycle expansion. Also $0\le P_i\le x$, so $0\le e\le x^2$.

For a fixed rung $i=(a,b)$ put $q(d)=W(a,d)/N$. Changing variables $c=r+a-b$ in the law $W(c,b)\mu(c)$ gives the same law $q(r)$. The local kernel $F(r,d)=f(r+d+a-b)$ is symmetric. With all local integrals taken under $q$, set $p=F1$, $k=\mathbb E p^2$, $v=Fp$ and $H=F^2$ (kernel composition). Then $\mathbb E p=h(i)$ and $h(i)^2\le k\le(25/3)h(i)$. Expanding the two squares, writing $h=h(i)$ temporarily, gives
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

Set $J=T^2-DT/6$. Two applications of positivity, to $J1-b1$ and $h-a1$, and $S1=4h/3$, give, for $a=1.183,\ b=1.117$,
$$
\operatorname{tr}J^*SJ\ge
\frac{64ab}{9}m_2-\frac{4b}{3}m_3-
\left(\frac{32ba^2}{9}+\frac{4b^2}{3}\right)m_1.
$$
Expanding the left side cyclically, using $\operatorname{tr}DTDT^2\le\operatorname{tr}D^2T^3$ by the arithmetic–geometric mean inequality and $T^2(i,i)\le(25/3)^2 h(i)$, gives
$$
t\ge \operatorname{tr}J^*SJ+\tfrac1{12}\mathbb E_\pi h^2 k(2k-h^2)-\tfrac{625}{972}m_4.
$$
The following polynomial inequality holds for every $h\ge0,\ h^2\le k\le(25/3)h$:
$$
P(h)+h^2 k(2k-h^2)/12-.437k\ge0,\qquad
P(h)=\tfrac{1321411}{140625}h^2-\tfrac{1117}{750}h^3-\tfrac{625}{972}h^4-11.95h+5.0996 .
$$
For an exact certificate, on $[0,.44]$ use $k\le H=(25/3)h$ and check
$$
P(h)+h^2 H(2H-h^2)/12-.437H\ge0 .
$$
This suffices because the difference between the expressions at $k$ and at $H$ is $(H-k)(5.244-h^2(2H+2k-h^2))/12\ge0$. On $[.44,1.16]$ complete the square in $k$ and use $h^2P(h)-(h^4+5.244)^2/96\ge0$. Above $1.16$ the minimum over $k\ge h^2$ is at $h^2$ so use $P(h)+h^6/12-.437h^2\ge0$. All three univariate checks use nonnegative coefficients in the basis $(h-l)^i(r-h)^{d-i}$ on each bounded interval $[l,r]$, of the appropriate degree $d$, with additional splits at $.8,.89,.98,1.295,1.43,1.565,1.632,1.7$, and a shifted monomial expansion beyond $1.7$. The exact coefficient lists are in **MixedSupport.lean**.

Substituting (2), the $m_2,m_3,m_4$ terms cancel. Rounding the constant and the coefficient of $x$ down yields
$$
t\ge .0656+6.039x + .437 Y .\tag{3}
$$

## 3. The zero-excluded deficit and two higher moments

Assume towards contradiction $t<1$. By (3), $x\le .155$. Since $u_0=0$ and $u$ is even, the terms $j=0,i$ in $2(x-P_i)=\sum_j(u_j^2-u_{j-i}^2)^2$ imply $x-P_i\ge u_i^4$ (the zero case is immediate). Thus
$$
z=\sum_i u_i^8,\qquad r=e-z,\qquad 0\le r\le e\le x^2 .
$$
For $w=\sum_i u_i^6$, summing $u_i^4(u_i^2-c)^2\ge0$ yields
$$
 z-2cw+c^2 x\ge0\qquad(c\in\mathbb R).\tag{4}
$$
Also define $r_i=x-P_i-u_i^4$, so $r=\sum_i u_i^4r_i$, and the mixed overlap
$$
 M_0=\sum_i u_i^2P_i r_i .
$$
For any real $p,q$,
$$
 M_0\le(x+q^2)Y-2(p+q)(x^2-e)+p^2w.\tag{5}
$$
Indeed the difference is $\sum_i u_i^2((P_i-pu_i^2)^2+P_i(u_i^2-q)^2)\ge0$. This is **G12.Deficit.mixed_tangent** in **MixedBudget.lean**.

## 4. A positive trial in every momentum

Work in standard counting coordinates, putting $w_{ab}=\sqrt{f(a+b)}/N$. For frequency pairs define
$$
 V_{ij}(a,b)=w_{ab}\sqrt{s_i s_j}\,\alpha_i\chi_i(a)\overline{\chi_j(b)} .
$$
Then $T=\sum_{i,j}V_{ij} V_{ji}^*$ by Fourier inversion. Let $U$ have columns $(V_{ij}-V_{ji})/\sqrt2$ on unordered distinct pairs, with zero ordered first. Splitting into symmetric and antisymmetric parts gives $-T\preceq UU^*$. Set $M=U^*U$. For any orthonormal family $v_j$,
$$
 \sum_j \langle v_j,Tv_j\rangle_+^5\le t+\operatorname{tr} M^5.
$$
Indeed Jensen and Bessel in a $T$ eigenbasis bound the left side by the positive fifth spectral mass. For any unit eigenvector with negative eigenvalue $\lambda$, $-\lambda\le\langle v,UU^*v\rangle$, so $-\lambda^5\le\langle v,(UU^*)^5v\rangle$ by Jensen. No commutation is needed.

Take one trial vector per momentum $h$ (here a frequency, not the local degree):
$$
v_h(a,b)=w_{ab}\frac{\alpha_h\chi_h(a)+\overline{\chi_h(b)}}{\sqrt{2(1+s_h)}}.
$$
Changing variables to $(a,a+b)$ shows orthonormality. Only terms $i+j=h$ can contribute. With $\beta=\overline{\alpha_h}\alpha_i\alpha_j$, the overlap times $\sqrt{2(1+s_h)}$ is $\sqrt{s_i s_j}(s_i+\beta s_j)$. Consequently
$$
2(1+s_h)\langle v_h,Tv_h\rangle =
\sum_{i+j=h}s_i s_j[2s_i s_j+(s_i^2+s_j^2)\Re\beta].
$$
For $h=0$ the Rayleigh quotient is $1+x$. Otherwise the ordered pairs involving zero contribute $2u_h(1+u_h)^2$ and the rest at least $-2D_h$, where
$$
D_h=\tfrac12\sum_{i+j=h}u_i u_j(u_i-u_j)^2,\qquad r_h=x-P_h-u_h^4 .
$$
For any real $\theta$, summing $((u_i-u_j)^2-\theta u_i u_j)^2$ and retaining the two terms involving zero yields
$$
(4+2\theta)D_h\le x-u_h^4+(\theta^2/2-1)P_h.\tag{6}
$$
For $h=0$ this follows directly from evenness. Thus $4D_h\le r_h$. Since $u_h\le x^{1/4}\le63/100$, the supporting line of the fifth power at $u_h(1+u_h)$ gives
$$
(1+x)^5+\sum_h u_h^5(1+u_h)^5-\tfrac54(1+63/100)^3 r
\le t+\operatorname{tr}M^5 .\tag{7}
$$
See **PositiveTrace**, **PositiveMode**, **PositiveRatio**, **PositiveBound**, **PeakCross** and **FlexCross**.

## 5. Controlling the negative Gram matrix

Partition $M$ into diagonal blocks $A,Q$ (pairs involving zero and all other pairs) and a cross block $B$. Write $a,b,c$ for the Schatten-5 sizes of $A,B,Q$. The closed block-word expansion and trace Hölder give
$$
\begin{aligned}
\operatorname{tr} M^5 &\le a^5+c^5+5b^2(a+c)(a^2+c^2+b^2)\\
&\le 2.672a^5+1408b^5+1.07019c^5 .
\end{aligned}
$$
The second inequality uses weighted AM–GM on each degree-five monomial in the mixed term, at ratios $.583:.197:1.480$. The diagonal of $A$ is $u_i(1-u_i)$; hence $1.672a^5\le .112 x$ by maximizing $u(1-u)^5$. More importantly,
$$
\sum_i u_i^5(1+u_i)^5-a^5=10w+20z+2\sum_i u_i^{10}\ge10w+20z.
$$
For $B$, different rows have disjoint supports by frequency sum. Up to the ordering sign, the cross entry for $h=i+j$ includes the cancellation $(u_i-u_j)(1+\bar\alpha_h\alpha_i\alpha_j)/2$, so its row squared norm $d_h^2$ is at most $u_h D_h$. The important point is to retain *both* the overlap $P_h$ and the deficit $r_h$ in controlling the same cross row:
$$
 300000\,D_h^{10}\le x^3 P_h^3 r_h^4.
$$
When $P_h=0$, (6) for arbitrarily large $\theta$ gives $D_h=0$. Otherwise write $a=D_h$, $v=P_h$ temporarily. In (6) set $\theta=2a/v$ to obtain
$$
2a^2+4av\le r_hv,\qquad
2a^2+4av+v^2\le xv .
$$
Now
$$
 300000\,a^{10}v^4\le(2a^2+4av+v^2)^3(2a^2+4av)^4.
$$
This is a polynomial with a direct certificate: substituting either $a=5v/3+s$ or $v=3a/5+s$ gives a right-minus-left difference with nonnegative coefficients for $s\ge0$. Combining and cancelling $v^4$ proves the claim. Thus
$$
300000\,d_h^{20}\le(u_h^2P_h r_h)^3(x^3u_h^4r_h).
$$
Hölder with exponents $4/3,4$, and then weighted AM–GM, give
$$
300000\,b^{20}=300000\Big(\sum_h d_h^5\Big)^4
\le x^3 r M_0^3,\qquad
b^5\le .027725 xM_0+.0165r.
$$
For the last step use $256s^3t\le27(s+t)^4$ with $s=.027725xM_0,t=.0165r$.

For the second diagonal block write $Q=D_0+R$, where $D_0$ has entries $\lambda_{ij}=u_i u_j$ on distinct nonzero pairs. Product-law orthonormality gives $-KD_0\preceq R\preceq KD_0$ for $K=22/3$. Put $S_0=\operatorname{tr}D_0^3R^2$. Projecting each centered Gram row onto ordered characters, then using the weighted variance identity on unordered pairs, gives, for $F_i=\widehat{f-1}(i)$,
$$
S_0\le\tfrac12\sum_k u_k^2\sum_{i<j}u_i^4u_j^4
 |\bar\alpha_i F_{i-k}-\bar\alpha_j F_{j-k}|^2
 \le\tfrac12 x(x^2-e).
$$
Indeed only columns $(k,l)$ with $i+j=k+l$ contribute. The two ordered projections have equal magnitudes by even conjugacy; their antisymmetric combination costs at most the sum of their squared magnitudes weighted by $u_k^2,u_l^2$ by Cauchy and $2u_k u_l\le u_k^2+u_l^2$. The variance formula then drops a nonnegative squared mean.

The $j$-letter perturbation costs for $2\le j\le 5$ are bounded per cyclic word by $K^{j-2} S_0$. This follows by diagonalizing $R$, using $|\rho|\le K\langle v,D_0v\rangle$ on a unit eigenvector, then scalar moment comparison for $D_0$ against $v$. For the two mixed word patterns pair terms using $s^2t+st^2\le s^3+t^3$ on nonnegative eigenvalue magnitudes in the $D_0$ or $R$ eigenbasis. The terms of orders zero and one cost at most $(1+5\max u_i)\operatorname{tr}D_0^5$, with $\max u_i\le63/100$ and $\operatorname{tr} D_0^5\le xw/2$ by $2u_i u_j\le u_i^2+u_j^2$. Thus
$$
c^5\le \tfrac{83}{40}xw+
\tfrac12(10+10K+5K^2+K^3)x(x^2-e)
= \tfrac{83}{40}xw+\tfrac{10079}{27}x(x^2-e).
$$
After rounding upwards all together,
$$
\operatorname{tr}M^5-a^5\le .112x+39.04xM_0+23.232r+399.5x(x^2-e)+2.23xw.\tag{8}
$$
See **TraceMix**, **Projection**, **QConnect**, **Cross**, **FlexCross**, **FlexDiag**, **Block**, **FlexMixed**, **MixedBudget**, **MixedBound**, **MixedYoung** and their imports.

## 6. Two quadratic certificates

Combining (7) and (8), use $r=e-z\ge0$ and $23.232+\tfrac54(1+.63)^3\le28.65$. After dropping $5x^4+x^5\ge0$ it suffices to prove
$$
4.888x+10x^2+10x^3-399.5x(x^2-e)-39.04xM_0-28.65e+48.65z+(10-2.23x)w\ge0.
$$
Choose $p=1.78,\ q=.05$ in (5) and put
$$
 H=399.5-2(39.04)(p+q),\quad V=2.23+39.04p^2,\quad Y_0=(.9344-6.039x)/.437 .
$$
By (3), $Y\le Y_0$. Substitute (5), then use (4) with $c=(Vx-10)/(2\cdot48.65)$. This gives the lower bound
$$
 x\left[4.888+10x+(10-H)x^2-39.04(x+q^2)Y_0
       -\frac{(Vx-10)^2}{4\cdot48.65}\right]+(Hx-28.65)e.
$$
As $0\le e\le x^2$, the expression is nonnegative if both quadratics
$$
 R_j(x)=4.888+10x+(10-H)x^2-39.04(x+q^2)Y_0
       -\frac{(Vx-10)^2}{4\cdot48.65}
       +jx(Hx-28.65),\qquad j=0,1,
$$
are nonnegative. Exact rational substitution gives positive leading coefficients and minimum values exceeding $.02$ in both cases. **MixedSOS.lean** checks this directly by using $x(x-a)^2\ge0$ for $a=.139,.141$ in the first case and $a=.093,.095$ in the second.

Hence $t\ge1$, contradicting the assumption at the start of §3. The formal theorem only claims the weak inequality; it does not classify equality cases.
