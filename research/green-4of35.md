# Two-sided phase and coupled positive modes at density 4/35

This is a proof guide for the accompanying Lean files. It gives a **partial** result for [Green, Open Problems, no. 12, p. 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). It does not assert priority or resolve the unrestricted question. The rung and rectangle methods have antecedents in [Peng–Wu](https://zenodo.org/records/25032663); the quadratic test adapts the [quarter-density argument](https://itsdavis.com/solved-conjectures/results/green-12-abelian-mobius-ladder/quarter/). All terminating decimals below denote exact rationals. Numbers in parentheses refer to the equations in this guide.

**Claim.** For any finite abelian group $G$, and any $f:G\to[0,35/4]$ of uniform mean one,
$$
t=\mathbb E_{a,b\in G^5}\prod_{i\in\mathbb Z/5}\prod_{d=-1}^1 f(a_i+b_{i+d})\ \ge 1.
$$
Taking $f=N1_A/m$, with $N=|G|\le 35m/4$ and $m=|A|$, and shifting the $b$ indices by one, gives $m^{15}\le N^5 L$, counting labelled tuples with the three required offsets $0,1,2$ and allowing repetitions.

The key is to couple two estimates that might otherwise leave a gap. A local four-cycle lower bound detects a cubic Fourier moment $Y$. A mixed overlap estimate charges the off-diagonal spectral interaction simultaneously to that same moment and to a zero-excluded deficit. In addition, a trial vector in each Fourier momentum supplies two complementary lower bounds: one keeps its cross-block gain, the other uses the covariance of a cubic Fourier sum. We take a convex combination whose weights vary with the fourth Fourier moment. On the other side of the ledger we keep the phase of the second antisymmetric projection. Its four-frequency correlation may have either sign, but the same overlap deficit controls how negative it can be.

## 1. Statistics and the conditional four-cycle bound

Use uniform measure $\mu$ on $G$, $W(a,b)=f(a+b)$ and the probability measure $\pi=W\mu^2$. On $L^2(\pi)$ let $T$ have kernel $T((a,b),(c,d))=W(a,d)W(c,b)$. The notation $T^j(i,i)$ below refers to the kernel with respect to $\pi$, so traces integrate the diagonal against $\pi$. The Lean matrices absorb square roots of point masses. The expanded trace is $t=\operatorname{tr}T^5$. Put $h=T1$, $D=\operatorname{diag}(h)$, $m_j=\mathbb E_\pi h^j$.

Write $\widehat f(j)=s_j\alpha_j$ with $s_j\ge0$, $|\alpha_j|=1$, using the conjugate character in the transform. Set the phase to one at vanishing coefficients. Let $u_0=0$ and $u_j=s_j$ otherwise. All frequency sums are unnormalized. Define
$$
x=\sum u_i^4,\quad P_i=\sum_j u_j^2 u_{j-i}^2,\quad
Y=\sum_i u_i^2P_i,\quad e=\sum_i u_i^4(x-P_i).
$$
Parseval gives $\sum u_i^2\le31/4$ and $m_1=1+x$ by the four-cycle expansion. Also $0\le P_i\le x$, so $0\le e\le x^2$.

For a fixed rung $i=(a,b)$ put $q(d)=W(a,d)/N$. Changing variables $c=r+a-b$ in the law $W(c,b)\mu(c)$ gives the same law $q(r)$. The local kernel $F(r,d)=f(r+d+a-b)$ is symmetric. With all local integrals taken under $q$, set $p=F1$, $k=\mathbb E p^2$, $v=Fp$ and $H=F^2$ (kernel composition). Then $\mathbb E p=h(i)$ and $h(i)^2\le k\le(35/4)h(i)$. Expanding the two squares, writing $h=h(i)$ temporarily, gives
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

Set $J=T^2-DT/6$. Two applications of positivity, to $J1-b1$ and $h-a1$, and $S1=4h/3$, give, for $a=1.221,\ b=1.182$,
$$
\operatorname{tr}J^*SJ\ge
\frac{64ab}{9}m_2-\frac{4b}{3}m_3-
\left(\frac{32ba^2}{9}+\frac{4b^2}{3}\right)m_1.
$$
Expanding the left side cyclically, using $\operatorname{tr}DTDT^2\le\operatorname{tr}D^2T^3$ by the arithmetic–geometric mean inequality and $T^2(i,i)\le(35/4)^2 h(i)$, gives
$$
t\ge \operatorname{tr}J^*SJ+\tfrac1{12}\mathbb E_\pi h^2 k(2k-h^2)-\tfrac{1225}{1728}m_4.
$$
The following polynomial inequality holds for every $h\ge0,\ h^2\le k\le(35/4)h$:
$$
P(h)+h^2 k(2k-h^2)/12-.403k\ge0,\qquad
P(h)=\tfrac{160358}{15625}h^2-\tfrac{197}{125}h^3-\tfrac{1225}{1728}h^4-13.148h+5.526 .
$$
For an exact certificate, on $[0,.50]$ use $k\le H=(35/4)h$ and check
$$
P(h)+h^2 H(2H-h^2)/12-.403H\ge0 .
$$
This suffices because the difference between the expressions at $k$ and at $H$ is $(H-k)(4.836-h^2(2H+2k-h^2))/12\ge0$. On $[.50,1.14]$ complete the square in $k$ and use $h^2P(h)-(h^4+4.836)^2/96\ge0$. Above $1.14$ the minimum over $k\ge h^2$ is at $h^2$ so use $P(h)+h^6/12-.403h^2\ge0$. All three univariate checks use nonnegative coefficients in the basis $(h-l)^i(r-h)^{d-i}$ on each bounded interval $[l,r]$, of the appropriate degree $d$, with additional splits at $.82,.98,1.33,1.52,1.71,1.9$, and a shifted monomial expansion beyond $1.9$. The exact coefficient lists are in **BilatSupport.lean**.

Substituting (2), the $m_2,m_3,m_4$ terms cancel. Rounding the constant and the coefficient of $x$ down yields
$$
t\ge -.1035+6.228x + .403 Y .\tag{3}
$$

## 3. The zero-excluded deficit and two higher moments

Assume towards contradiction $t<1$. By (3), $x\le .178$. Since $u_0=0$ and $u$ is even, the terms $j=0,i$ in $2(x-P_i)=\sum_j(u_j^2-u_{j-i}^2)^2$ imply $x-P_i\ge u_i^4$ (the zero case is immediate). Thus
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
Write $U_3=\sum_i u_i^3P_i,\ V_5=\sum_i u_i^5$. For any real $p,q,\rho$,
$$
 M_0-2\rho U_3\le(x+q^2)Y-2(p+q)(x^2-e)+p^2w-2\rho p V_5+\rho^2x.\tag{5}
$$
Indeed the difference is $\sum_i u_i^2((P_i-pu_i^2+\rho u_i)^2+P_i(u_i^2-q)^2)\ge0$. This is **G12.Deficit.mixed_cubic** in **TrialBudget.lean**.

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
For $h=0$ this follows directly from evenness. Thus $4D_h\le r_h$. We now obtain **two** bounds for the same trial. Write $\nu=\operatorname{tr}M^5$, $q_h=\langle v_h,Tv_h\rangle$ and $F_i=\widehat{f-1}(i)$. Partition $M$ into diagonal blocks $A,Q$ (pairs involving zero and all other pairs) and a cross block $B$. Let $d_h$ be the norm of the row of $B$ belonging to $(0,h)$, with $d_0=0$. The diagonal block $A$ is diagonal, with entries $u_h(1-u_h)$. Write $a,b,c$ for the respective Schatten-5 sizes of $A,B,Q$. Then $a^5\le.067x$ by maximizing $u(1-u)^5$, and
$$
\sum_h u_h^5(1+u_h)^5-a^5=10w+20z+2\sum_h u_h^{10}\ge10w+20z.
$$

**First bound: retain the cross-row gain.** For $h\ne0$, the identity
$$
4d_h^2=u_h\sum_{i+j=h} u_i u_j(u_i-u_j)^2(1+\Re\beta)
$$
follows by expanding the two antisymmetric columns. In particular $d_h^2\le u_h D_h$. For $s=u_i,\ v=u_j$ and $\xi=\Re\beta$,
$$
8sv(s-v)^2(1+\xi)\le 4sv(2sv+(s^2+v^2)\xi)+(s^2-v^2)^2 .
$$
Both sides are affine in $\xi$; the gaps at $-1,1$ are $(s-v)^4$ and $((s-v)^2-4sv)^2$, respectively. Summing over the non-axis pairs and accounting separately for the two axis pairs gives
$$
4(1+u_h)u_h\big(u_h(1+u_h)-q_h\big)+16d_h^2\le u_h r_h .
$$
Since $u_h\le x^{1/4}\le13/20$, the tangent to the positive-part fifth power at $u_h(1+u_h)$ yields, with $C_0=\sum_h u_h^3(1+u_h)^3d_h^2$ and $L_0=\tfrac54(1+.65)^3$,
$$
t+\nu\ge (1+x)^5+a^5+10w+20z-L_0r+20C_0.\tag{7}
$$
See **PositiveTrace**, **PositiveMode**, **PositiveRatio**, **PhasePairs**, **PositiveCross** and **FlexDiag**.

**Second bound: sum the phases before estimating.** For $h\ne0$ write
$$
(1+u_h)q_h=u_h(1+u_h)^2+P_h+R_h,\qquad
 R_h=\sum_i u_i^2\Re(\overline{\alpha_h} F_i F_{h-i}).
$$
Set $y(s)=\sum_i u_i^2 F_i\chi_i(s)$. By orthogonality $\mathbb E f y=x$ and $\mathbb E f |y|^2=w+\sum_h u_h^3 R_h\ge x^2$ by Cauchy under $f\mu$. Thus a weighted sum of the signed $R_h$ has a lower bound even when individual phases are unfavorable.

Use $\delta=13/25,\ \tau=7/5,\ C=\delta^2/\tau^3,\ A_1=(5-3\tau)\delta-2C,\ B_1=(10-3\tau)\delta-C$. The scalar inequality
$$
 (q_+)^5\ge (5q-3s)D-D^2/s^3\quad(s>0,\ D\ge0)
$$
follows from $5qD\le(q_+)^5+4D^{5/4}$ and $4D^{5/4}\le3sD+D^2/s^3$. Apply it with $q=q_h,\ D=\delta u_h^3(1+u_h),\ s=\tau u_h$ when $u_h>0$; zero coefficients require just nonnegativity. Summing over nonzero momenta and adding $q_0^5$ gives
$$
 t+\nu\ge (1+x)^5+2.6(x^2+U_3)+A_1 x+B_1V_5-C\sum_i u_i^3 .
$$
On $[0,.65]$ the polynomial
$$
9v^6-13.4v^4+(B_1+2.6\cdot1.74)v^3-.64v^2-Cv+.0111
$$
has nonnegative Bernstein coefficients after splitting at $.132$. Multiply by $v^2$ and sum over $v=u_i$. Since $\sum_i u_i^2\le31/4$,
$$
 t+\nu\ge(1+x)^5+2.6(x^2+U_3-1.74V_5)+(.64+A_1)x+13.4w-9z-.0111\cdot31/4.\tag{8}
$$
See **TrialPhase**, **TrialRay**, **TrialBudget** and **Trial35**.

## 5. The mixed and diagonal costs

The closed block-word expansion and trace Hölder give
$$
\begin{aligned}
\nu&\le a^5+c^5+5b^2(a+c)(a^2+c^2+b^2)\\
&\le 2.97a^5+630b^5+1.135c^5.
\end{aligned}
$$
The second inequality uses weighted AM–GM on each degree-five monomial in the mixed term, at ratios $.583:.232:1.286$; $1.97a^5\le .132x$.

**Mixed block.** Given the momentum, each column of $B$ has at most one nonzero entry, so $b^5=\sum_i d_i^5$. For $u_i>0$ set $E_i=d_i^2/u_i$ and otherwise set $E_i=0$; the cross row then vanishes. Thus $E_i\le D_i$, so (6) gives
$$
 (4+2\theta)E_i\le r_i+\tfrac12\theta^2P_i\quad(\theta\ge0)
$$
and hence, locally writing $A,B$ for scalars, we have $A=2E_i^2+4E_iP_i\le r_iP_i$ and $B=A+P_i^2\le xP_i$. This uses $\theta=2E_i/P_i$ when $P_i>0$ and an arbitrarily large $\theta$ otherwise. The following two exact scalar certificates hold:
$$
 310000 E_i^{10}P_i^4\le B^3A^4,\qquad (135/4)E_i^3P_i\le BA .
$$
For the first, expand after $E_i=25P_i/14+s$ or $P_i=14E_i/25+s$; for the second, after $E_i=37P_i/16+s$ or $P_i=16E_i/37+s$. Each right-minus-left has only nonnegative coefficients. Thus
$$
 310000E_i^{10}\le x^3P_i^3r_i^4,\qquad
 38400E_i^9\le x^3 P_i^3 r_i^3
$$
using $(135/4)^3\ge38400$. Combine with weights $q\ge0$ and $20E_i$, then multiply by $u_i^{10}$. Since $(1+u_i)^3\ge1$, writing $G_i=u_i^3(1+u_i)^3d_i^2$ gives
$$
 (310000q+768000)d_i^{20}
 \le (x u_i^2 P_i r_i)^3(q u_i^4 r_i+20G_i).
$$
Hölder and $\sum_i u_i^4r_i=e-z$ imply
$$
 (310000q+768000)(\sum_i d_i^5)^4\le(xM_0)^3(q(e-z)+20\sum_iG_i).
$$
Whenever $27\beta^4\le256p^3(310000q+768000)$ with $p,q\ge0$, apply $256s^3t\le27(s+t)^4$ to deduce
$$
 \beta\sum_i d_i^5\le p xM_0+q(e-z)+20\sum_iG_i .
$$
For the final budget take $(\beta,p,q)=(4375/2,6325/72,325/36)$ and multiply by $.288$. This pays $630\sum_i d_i^5$ with $25.3xM_0+2.6(e-z)$ and $.288\cdot20C_0$ from the available cross gain. See **MixGain.lean**.

For the second diagonal block write $Q=D_0+R$, where $D_0$ has entries $\lambda_{ij}=u_i u_j$ on distinct nonzero pairs. Product-law orthonormality gives $-KD_0\preceq R\preceq KD_0$ for $K=31/4$. Put $S_0=\operatorname{tr}D_0^3R^2$. We estimate $S_0$ by retaining a phase in the antisymmetric projection, rather than bounding the two ordered components separately.

Let $F_i=\widehat{f-1}(i)$, $A_{ik}=\overline{\alpha_i}F_{i-k}$, $\Delta_{ijk}=A_{ik}-A_{jk}$ and $C_i(k)=F_k F_{i-k}$. Only entries with $i+j=k+l$ can contribute. There,
$$
 R_{ij,kl}=\tfrac12\sqrt{u_i u_j u_k u_l}
   (\alpha_k\Delta_{ijk}-\alpha_l\Delta_{ijl}),\qquad
 \overline{\Delta_{ijl}}=-\alpha_i\alpha_j\Delta_{ijk}.
$$
Expand the squared magnitude and use $2u_k u_l\le u_k^2+u_l^2$ only on the sum of the squared magnitudes, not on the real cross term. Combining $k$ and $l=i+j-k$ and passing from unordered to ordered pairs gives
$$
 8S_0\le\sum_{i,j,k}u_i^4 u_j^4\left[
 u_k^2|\Delta_{ijk}|^2+
 \Re\left(\alpha_i\alpha_j F_k F_{k-i-j}\Delta_{ijk}^2\right)\right].
$$
The factor is four from each unordered column pair's norm bound after combining $k,l$, then two from the row swap. Diagonal rows or columns contribute zero. Extending the frequency sums to columns with a zero index can only add nonnegative terms: the phase term then vanishes.

The first term by weighted variance is $2x(x^2-e)-2J_0$ with $J_0=\sum_k u_k^2|\sum_i u_i^4 A_{ik}|^2$. On expanding the phase term each of its two square terms gives
$$
 \Re\sum_d F_d^2 \left(\sum_i u_i^4 A_{id}\right)^2\le J_0
$$
by $d=i-k$ and $j\mapsto-j$ (or swapping $i,j$ first). These bounds cancel the subtracted mean. The remaining term has no arbitrary phase factors:
$$
 4S_0\le x(x^2-e)-T_0,\qquad
 T_0=\sum_{i,j,k}u_i^4 u_j^4\Re(C_i(k)\overline{C_i(k-j)}).
$$
**Two-sided correlation.** To control $T_0$ we use symmetry between the two shifts. Put $b_i=u_i^2$, $a_i=b_i^2$, $x=\sum_i a_i$, $P_i=\sum_j b_j b_{j-i}$ and $S=\sum_i a_iP_i=x^2-e$. Use
$$
C_i(k)=F_k F_{i-k},\qquad H_{ij}=\Re\sum_k C_i(k)\overline{C_i(k-j)},\qquad Q_i=\sum_j a_j H_{ij},\qquad T_0=\sum_i a_i Q_i.
$$
Since $F_{-k}=\overline{F_k}$, the summand of $H_{ij}$ is the real part of $F_k F_{i-k} F_{j-k} F_{k-i-j}$ and is symmetric in $i,j$. Cauchy gives $|H_{ij}|\le P_i$ and, by symmetry, $|H_{ij}|\le P_j$, hence $|Q_i|\le S$.

Write $M$ for convolution with $a$, self-adjoint as $a$ is even. For any $\eta>0$, expanding the smaller of the two squares $\|MC_i\pm \eta x C_i\|_2^2$ gives
$$
2\eta x|Q_i| \le \sum_j (a*a)_j H_{ij}+\eta^2 x^2 P_i.
$$
Multiplying by $a_i$, summing in $i$ and using symmetry a second time yields
$$
2\eta x\sum_i a_i |Q_i|\le R+\eta^2 x^2 S,\qquad R=\sum_i (a*a)_i Q_i.
$$

Now let $d=11/15$, $\eta=3/4$, $L=11/4$, $c=d+4\eta$, $\gamma=d+2\eta=67/30$. For $p,q\ge0$ and $|v|,|w|\le S$ we have
$$
(q^2-\gamma p^2)v+(p^2-\gamma q^2)w
\le 2\eta(p^2|v|+q^2|w|)+L S(q-p)^2.
$$
Indeed by symmetry take $p\le q$. After moving the absolute values to the left, bound the two terms by $S(q^2-cp^2)_+$ and $S(dq^2-p^2)_+$ respectively. The sum of these two positive parts without $S$ is at most $L(q-p)^2$: each single term and their sum follow from
$$
(\ell-k)(kq^2-\ell p^2)=k\ell(q-p)^2-(\ell p-kq)^2
$$
with $(k,\ell)=(1,c),(d,1),(1+d,1+c)$, since $k<\ell$ and $k\ell\le L(\ell-k)$ in each case.

Apply the scalar bound with $(p,q,v,w)=(b_i,b_{i-j},Q_i,Q_{i-j})$, then multiply by $a_j$ and sum. Evenness of $a$ and $\sum_i(b_i-b_{i-j})^2=2(x-P_j)$ yield
$$
R-\gamma x T_0 \le 2\eta x\sum_i a_i |Q_i| + L S e.
$$
The two occurrences of $R$ cancel exactly, leaving the division-free estimate
$$
\gamma x T_0\ge -(\eta^2 x^2+Le)(x^2-e).
$$
This step is formalized in **ShiftScalar.lean**, **Bilateral.lean** and **PhaseShift.lean**. Since the projected trace cost obeys $4S_0\le x(x^2-e)-T_0$ as above, it follows that
$$
\frac{54611}{64}S_0\le\frac{2781}{10}x^3-112xe .
$$
For $x>0$ multiply through by $x$ and use $(e-\tfrac{41}{200}x^2)^2\ge0$, $x^4,x^2e\ge0$; for $x=0$ use the nonnegative first-projection bound. This is checked in **BilatUpper.lean**.

The $j$-letter perturbation costs for $2\le j\le 5$ are bounded per cyclic word by $K^{j-2} S_0$. This follows by diagonalizing $R$, using $|\rho|\le K\langle v,D_0v\rangle$ on a unit eigenvector, then scalar moment comparison for $D_0$ against $v$. For the two mixed word patterns pair terms using $s^2t+st^2\le s^3+t^3$ on nonnegative eigenvalue magnitudes in the $D_0$ or $R$ eigenbasis. The terms of orders zero and one cost at most $(1+5\max u_i)\operatorname{tr}D_0^5$, with $\max u_i\le13/20$ and $\operatorname{tr} D_0^5\le xw/2$ by $2u_i u_j\le u_i^2+u_j^2$. Thus
$$
c^5\le \tfrac{17}{8}xw+
(10+10K+5K^2+K^3)S_0
\le \tfrac{17}{8}xw+278.1x^3-112xe.
$$
Putting this together with the mixed block estimate, rounding outwards, and using $.288\le1-4x$ gives
$$
\nu\le a^5+.132x+25.3xM_0+2.6r+315.65x^3-127.1xe+2.413xw+(1-4x)\cdot20C_0.\tag{9}
$$
See **TraceMix**, **Projection**, **QConnect**, **Cross**, **FlexCross**, **FlexDiag**, **Block**, **BilatYoung** and their imports.

## 6. Closing the budget

Combine (7) and (8) with weights $1-4x$ and $4x$ respectively, then subtract (9). Use $a^5\le.067x$ for the remaining $-4xa^5$ term and (5) with
$$
p=1.74,\qquad q=.05,\qquad \rho=52/253 .
$$
Indeed $2(25.3)\rho=4(2.6)$, cancelling $U_3$ and $V_5$. By (3) we may replace $Y$ by $Y_*=(1.1035-6.228x)/.403$ in the cost. Drop $5x^4+x^5\ge0$. Define
$$
\begin{aligned}
D(x)&=2.6+(1-4x)L_0,\qquad E(x)=(127.1-50.6(p+q))x-D(x),\\
W(x)&=10(1-4x)+4x\cdot13.4-(2.413+25.3p^2)x,\\
Z(x)&=D(x)+20(1-4x)-36x,\\
J(x)&=4.868-4\cdot.0111\cdot31/4+(10+4(.64+A_1-.067)-25.3\rho^2)x\\
&\qquad +(10+4\cdot2.6-315.65+50.6(p+q))x^2 -25.3(x+q^2)Y_* .
\end{aligned}
$$
We obtain
$$
 t-1\ge xJ(x)+E(x)e+W(x)w+Z(x)z .
$$
As $0\le x\le.178$, $Z(x)\ge 3.5$. There are two cases.

- If $W(x)\ge0$, use $0\le e\le x^2$ and $w,z\ge0$. Both $J(x)$ and $J(x)+xE(x)$ are positive quadratics: their leading coefficients are positive and direct rational substitution gives minima greater than $.1$.
- If $W(x)<0$, then $.15\le x\le .178$ and $E(x)\ge0$. Apply (4) with $c=-W(x)/7$ to get $W(x)w+3.5z\ge-xW(x)^2/14$. On this interval the quadratic $J(x)-W(x)^2/14$ is concave and positive at both endpoints, hence positive throughout.

The exact linear combinations are checked in **BilatSOS.lean**, using $x(x-a)^2\ge0$ at $a=.150,.153$ or $.130,.132$ in the first case and the products of $x,x-.15,.178-x$ in the second. Thus $t\ge1$ in contradiction to §3. The formal theorem only claims the weak inequality and does not classify equality cases.

