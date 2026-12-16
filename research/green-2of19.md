# Folding the fourth trace to reach density 2/19

This is a proof guide for the accompanying Lean files. It gives a **partial** result for [Green, Open Problems, no. 12, p. 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). It does not assert priority or resolve the unrestricted question. The rung and rectangle methods have antecedents in [Peng–Wu](https://zenodo.org/records/25032663); the quadratic test adapts the [quarter-density argument](https://itsdavis.com/solved-conjectures/results/green-12-abelian-mobius-ladder/quarter/). All terminating decimals below denote exact rationals. Numbers in parentheses refer to the equations in this guide.

**Claim.** For any finite abelian group $G$, and any $f:G\to[0,19/2]$ of uniform mean one,
$$
t=\mathbb E_{a,b\in G^5}\prod_{i\in\mathbb Z/5}\prod_{d=-1}^1 f(a_i+b_{i+d})\ \ge 1.
$$
Taking $f=N1_A/m$, with $N=|G|\le 19m/2$ and $m=|A|$, and shifting the $b$ indices by one, gives $m^{15}\le N^5 L$, counting labelled tuples with the three required offsets $0,1,2$ and allowing repetitions.

A four-step trace folds onto a degree-weighted three-step trace for *every* nonnegative host; no Cayley symmetry is needed for that inequality. It lets us shift a rectangle-positivity test, with the variance of the rectangle degree appearing as a penalty. The same variance appears with the **opposite sign** in a family of positive spectral tests. Coupling these inequalities and keeping a pointwise bound on the overlap of each frequency yields a clipped quadratic. We also retain the phase of the second antisymmetric projection; a two-sided shift estimate bounds the cost of its possibly negative four-frequency correlation.

## 1. Statistics and a four-step fold

Use uniform measure $\mu$ on $G$, $W(a,b)=f(a+b)$ and the probability measure $\pi=W\mu^2$. On $L^2(\pi)$ let $T$ have kernel $T((a,b),(c,d))=W(a,d)W(c,b)$. The notation $T^j(i,i)$ below refers to the kernel with respect to $\pi$, so traces integrate the diagonal against $\pi$. The Lean matrices absorb square roots of point masses. The expanded trace is $t=\operatorname{tr}T^5$. Put $h=T1$, $D=\operatorname{diag}(h)$, $m_j=\mathbb E_\pi h^j$.

Write $\widehat f(j)=s_j\alpha_j$ with $s_j\ge0$, $|\alpha_j|=1$, using the conjugate character in the transform. Set the phase to one at vanishing coefficients. Let $u_0=0$ and $u_j=s_j$ otherwise. All frequency sums are unnormalized. Define
$$
x=\sum u_i^4,\quad P_i=\sum_j u_j^2 u_{j-i}^2,\quad e=\sum_i u_i^4(x-P_i).
$$
Parseval gives $\sum u_i^2\le8.5$ and $m_1=1+x$ by the four-cycle expansion. Also $0\le P_i\le x$, so $0\le e\le x^2$.

Here is the fold:
$$
\operatorname{tr} T^4\le \operatorname{tr} D T^3 .\tag{1}
$$
For this inequality alone one can take arbitrary $W\ge0$, using the unnormalized-in-mass law $W\mu^2$. In the next formulas expectations over individual letters use the uniform law. Set
$$
\begin{aligned}
H(a,c,b)&=\mathbb E_y W(a,y)W(c,y)W(b,y),\\
B_b(y,z)&=W(b,y)W(b,z)\mathbb E_d W(d,y)W(d,z),\\
U_b(y,z)&=\mathbb E_{a,c}W(a,y)W(c,z)H(a,c,b)^2 .
\end{aligned}
$$
The cube graph underlying the trace gives
$$
\begin{aligned}
\operatorname{tr}T^4&=\mathbb E_{a,c,b,d}H(a,c,b)H(a,c,d)H(b,d,a)H(b,d,c)\\
&\le\mathbb E_{a,c,b,d}H(a,c,b)^2H(b,d,a)H(b,d,c)\\
&=\mathbb E_{b,y,z}B_b(y,z)U_b(y,z)\\
&\le\mathbb E_{b,y,z}B_b(y,z)U_b(y,y)=\operatorname{tr}DT^3 .
\end{aligned}
$$
The first inequality averages the two squares and swaps $b,d$. For the second, $U_b$ is positive semidefinite: expanding $H^2$ with columns $l,k$ gives the Gram integral of the functions $y\mapsto\mathbb E_a W(a,y)W(a,l)W(a,k)$ with weight $W(b,l)W(b,k)$. Thus $2U_b(y,z)\le U_b(y,y)+U_b(z,z)$, and $B_b$ is nonnegative and symmetric. The last equality follows from $U_b(y,y)=T^3((b,y),(b,y))$ and $\mathbb E_zB_b(y,z)=W(b,y)h(b,y)$. See **Fold4.lean**.

For the mean-one Cayley host, put $C_*=19/2$. The local estimates we need are
$$
 T^2(i,i)\le C_*^2h(i),\qquad h(i)^4\le T^3(i,i)\le C_*^2 h(i)^2.\tag{2}
$$
The upper bounds use $T(i,j)\le C_*^2$ on one factor (the middle factor for the cube). For the lower bound fix $i=(a,b)$ and give rows $c$ and columns $d$ probability laws $W(c,b)\mu(c)$ and $W(a,d)\mu(d)$, respectively. Then the mean of $W(c,d)$ under these laws is $h(i)$ and its four-cycle integral is $T^3(i,i)$. Two Cauchy–Schwarz inequalities give the result.

## 2. Three shifted tests

Rectangle positivity gives $S=T+D/3\succeq0$. For a real function on a rectangle weighted by all four $W$ factors, write $M,O,R,C$ for the integrals of the square at a corner, the opposite-corner product and the two same-row or same-column products, respectively. Then $M=\langle v,Dv\rangle$, $O=\langle v,Tv\rangle$. Conditioning on the rows and integrating the columns gives $R\ge |O|$ by the two-squares inequality; similarly $C\ge |O|$. The square of the alternating sum of the four values gives $M+O\ge R+C$, hence $M+3O\ge0$.

Set $J=T^2-DT/6+rT$ with $r\ge0$. Two applications of positivity, to $J1-b1$ and $h-a1$, and $S1=4h/3$, give for real $a$ and $b\ge0$,
$$
\operatorname{tr}J^*SJ\ge
(64ab/9+8br/3)m_2-(4b/3)m_3-
(32ba^2/9+4b^2/3)m_1.
$$
Write $R_r(h)=h^2/12-7rh/3-r^2$. Expanding the trace yields
$$
\begin{aligned}
\operatorname{tr}J^*SJ={}&t+\operatorname{tr}\left(DTDT^2/36-D^2T^3/9+2rT^4\right)\\
&+\operatorname{tr}\left((rD/3+r^2 I)T^3+D(D-6rI)^2 T^2/108\right).
\end{aligned}
$$
Use $\operatorname{tr} DTDT^2\le\operatorname{tr} D^2T^3$ by $2h_i h_j\le h_i^2+h_j^2$, then (1) on $2r\operatorname{tr}T^4$ and (2) on the last term:
$$
t\ge\operatorname{tr}J^*SJ+\mathbb E_\pi\left[R_r(h)T^3(i,i)-C_*^2h^2(h-6r)^2/108\right].
$$

Take the following three rows $(a,b,\theta,r,m,n)$:
$$
\begin{aligned}
 &(1.3452,1.3898,0,.03096,-.522,7.884),\\
 &(1.1821,1.1839,2.75,.03292,.092,6.565),\\
 &(1.2636,1.2828,1.5,.03211,-.144,7.278).
\end{aligned}
$$
For each, put
$$
\begin{aligned}
B(h)={}&(64ab/9+8br/3+\theta)h^2-(4b/3)h^3-C_*^2h^2(h-6r)^2/108\\
 &-(32ba^2/9+4b^2/3+n+2\theta)h+n+\theta-m .
\end{aligned}
$$
Check both $B(h)+R_r(h)h^4\ge0$ and $B(h)+R_r(h)C_*^2h^2\ge0$ for $h\ge0$. These are univariate polynomial checks: on $[0,2.7]$ bisect recursively until all coefficients in the basis $(h-l)^i(r'-h)^{d-i}$ at degree $d$ are nonnegative on each subinterval $[l,r']$. For $h\ge2.7$ use powers of $h-2.7$; again all coefficients are nonnegative. The actual expansions are in **FoldSupport.lean**. By (2) this proves $B(h)+R_r(h)T^3(i,i)\ge0$ whatever the sign of $R_r(h)$. Average and set $V=m_2-(1+x)^2\ge0$. Thus
$$
 t+\theta V\ge m+nx-\theta x^2 .\tag{3}
$$
See **FoldShift.lean** and **FoldLarge.lean**. Assume for contradiction $t<1$. Row one gives $0\le x\le.195$, so $u_i^4\le x$ implies $0\le u_i\le.67$. Rows two and three give
$$
V\ge v_1(x)=\frac{.092+6.565x-1}{2.75}-x^2,\qquad
V\ge v_2(x)=\frac{-.144+7.278x-1}{1.5}-x^2.\tag{4}
$$

## 3. Positive spectral tests and the variance identity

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
For $h=0$ the Rayleigh quotient is $1+x$. Otherwise the ordered pairs involving zero contribute $2u_h(1+u_h)^2$ and the other terms give the exact identity
$$
(1+u_h)q_h=u_h(1+u_h)^2+P_h+R_h,\qquad
 R_h=\sum_i u_i^2\Re(\overline{\alpha_h} F_i F_{h-i}),
$$
where $q_h=\langle v_h,Tv_h\rangle$ and $F_i=\widehat{f-1}(i)$. The absent $R_0$ does not matter since the summation below has weight $u_0^3=0$. By Fourier inversion,
$$
y(s)=\sum_i u_i^2 F_i\chi_i(s),\qquad h(a,b)=1+y(a+b)
$$
where $h(a,b)$ again denotes rectangle degree. Thus orthogonality and the definition of $\pi$ give
$$
w+\sum_i u_i^3R_i=\mathbb E_s f(s)|y(s)|^2
=m_2-2m_1+1=x^2+V,\qquad w=\sum_i u_i^6.\tag{5}
$$
This identity in **TrialVar.lean** retains the variance rather than discarding it by Cauchy.

Take $\delta=1.29,\ \tau=1.66,\ C=\delta^2/\tau^3,\ A_1=(5-3\tau)\delta-2C,\ B_1=(10-3\tau)\delta-C$. The scalar inequality
$$
 (q_+)^5\ge (5q-3s)D-D^2/s^3\quad(s>0,\ D\ge0)
$$
follows from $5qD\le(q_+)^5+4D^{5/4}$ and $4D^{5/4}\le3sD+D^2/s^3$. Apply it with $q=q_h,\ D=\delta u_h^3(1+u_h),\ s=\tau u_h$ when $u_h>0$; zero coefficients require just nonnegativity. Sum over nonzero momenta, use (5) and add $q_0^5$:
$$
 t+\operatorname{tr}M^5\ge(1+x)^5+6.45(x^2+V+\sum_i u_i^3P_i)+A_1x+B_1\sum_i u_i^5-C\sum_i u_i^3.\tag{6}
$$
Using the zero mode only gives $t+\operatorname{tr} M^5\ge (1+x)^5$. See **PositiveTrace**, **PositiveMode**, **TrialRay**, **TrialBudget**, **TrialVar** and **FoldYoung**.

## 4. The mixed spectral cost

Partition $M$ into diagonal blocks $A,Q$ (pairs involving zero and all other pairs) and a cross block $B$. Let $d_h$ be the norm of the row of $B$ belonging to $(0,h)$, with $d_0=0$. Write $a,b,c$ for the respective Schatten-5 sizes of $A,B,Q$. Since each column of $B$ has at most one nonzero entry by momentum, $b^5=\sum_h d_h^5$. The block $A$ is diagonal, giving $a^5=\sum_i (u_i(1-u_i))^5\le.067x$ by maximizing $u(1-u)^5$. The closed block-word expansion and trace Hölder give
$$
\begin{aligned}
\operatorname{tr}M^5&\le a^5+c^5+5b^2(a+c)(a^2+c^2+b^2)\\
&\le 4.78a^5+565b^5+1.127c^5.
\end{aligned}\tag{7}
$$
The second inequality uses weighted AM–GM on each degree-five monomial in the mixed term, at ratios $.37:.18:1$.

Set $r_i=x-P_i-u_i^4,\ e=\sum_i u_i^4(x-P_i),\ z=\sum_i u_i^8$. Since $u_0=0$ and $u$ is even, the terms $j=0,i$ in $2(x-P_i)=\sum_j(u_j^2-u_{j-i}^2)^2$ imply $r_i\ge0$ (the zero case is immediate). In particular $0\le e-z\le e\le x^2$. For $h\ne0$, expansion of the two antisymmetric columns gives
$$
4d_h^2=u_h\sum_{i+j=h}u_i u_j(u_i-u_j)^2(1+\Re\beta)
 \le 4u_h D_h,\qquad D_h=\tfrac12\sum_{i+j=h}u_i u_j(u_i-u_j)^2.
$$
Let $E_h=d_h^2/u_h$ when $u_h>0$, and $0$ otherwise. For any $\theta\ge0$, summing $((u_i-u_j)^2-\theta u_i u_j)^2$ and retaining the two terms involving zero yields
$$
(4+2\theta)E_h\le (4+2\theta)D_h\le r_h+\tfrac12\theta^2P_h .
$$
Hence $D'=2E_h^2+4E_hP_h\le r_hP_h$ and $D'+P_h^2\le xP_h$. Use $\theta=2E_h/P_h$ when $P_h>0$ and an arbitrarily large $\theta$ otherwise. An exact scalar certificate is
$$
310000E_h^{10}P_h^4\le(D'+P_h^2)^3(D')^4.
$$
Indeed expand after $E_h=25P_h/14+s$ or $P_h=14E_h/25+s$; each right-minus-left has only nonnegative coefficients for $s\ge0$. This gives $310000E_h^{10}\le x^3P_h^3r_h^4$, also true when $P_h=0$ as then $E_h=0$. Multiplying by $u_h^{10}$ and applying Hölder yields
$$
310000(b^5)^4\le (x M_0)^3(e-z),\qquad M_0=\sum_i u_i^2P_i r_i.
$$
Since $27\cdot565^4\le256\cdot20.1^3\cdot310000\cdot4.3$, the inequality $256s^3t\le27(s+t)^4$ gives
$$
565b^5\le20.1xM_0+4.3(e-z).\tag{8}
$$
See **FlexCross**, **MixGain** and **FoldYoung**.

## 5. The second diagonal block

For the second diagonal block write $Q=D_0+R$, where $D_0$ has entries $\lambda_{ij}=u_i u_j$ on distinct nonzero pairs. Product-law orthonormality gives $-KD_0\preceq R\preceq KD_0$ for $K=8.5$. Put $S_0=\operatorname{tr}D_0^3R^2$. We estimate $S_0$ by retaining a phase in the antisymmetric projection, rather than bounding the two ordered components separately.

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
1070.375S_0\le370.88x^3-222.9xe .
$$
For $x>0$ multiply through by $x$ and use $(e-.33x^2)^2\ge0$, $x^4,x^2e\ge0$; for $x=0$ use the first-projection bound. This step is checked in **FoldUpper.lean**.

The $j$-letter perturbation costs for $2\le j\le 5$ are bounded per cyclic word by $K^{j-2} S_0$. This follows by diagonalizing $R$, using $|\rho|\le K\langle v,D_0v\rangle$ on a unit eigenvector, then scalar moment comparison for $D_0$ against $v$. For the two mixed word patterns pair terms using $s^2t+st^2\le s^3+t^3$ on nonnegative eigenvalue magnitudes in the $D_0$ or $R$ eigenbasis. The terms of orders zero and one cost at most $(1+5\max u_i)\operatorname{tr}D_0^5$, with $\max u_i\le.67$ and $\operatorname{tr} D_0^5\le xw/2$ by $2u_i u_j\le u_i^2+u_j^2$. Consequently
$$
c^5\le 2.175xw+1070.375S_0\le2.175xw+370.88x^3-222.9xe.
$$
Combining (7) and (8), and rounding outwards, yields
$$
\operatorname{tr}M^5\le4.78a^5+20.1xM_0+4.3(e-z)+418x^3-251xe+2.46xw.\tag{9}
$$

## 6. A clipped quadratic for each frequency

For $x\le.10$, $M_0\le 17x^2/8$ by $P_i r_i\le x^2/4$ and $\sum_i u_i^2\le8.5$. Use $w\le x,\ e\le x^2,\ a^5\le .067x$ in (9). The zero-mode bound from §3 now implies
$$
 t-1\ge(1+x)^5-1-4.78\cdot.067x-6.76x^2-460.7125x^3\ge0 .
$$
Indeed the right side is $x(4.67974+3.24x-450.7125x^2+5x^3+x^4)$.

For $.10\le x\le.195$ use the following rows, with either choice valid at endpoints. Here $v$ is a lower bound on $V$ by (4), $\xi$ a dual price and $\sigma$ a clipping threshold.
$$
\begin{array}{c|ccc}
x & v & \xi & \sigma\\ \hline
[.10,.13] & 0 & 62x-6.2 & .34\\
[.13,.147]& 0 &61x-5.84&.28\\
[.147,.175]&v_1(x)&25x-.495&.25\\
[.175,.195]&v_2(x)&28x-1.02&.235
\end{array}
$$
In (6) round $C$ **up** to $.364$ throughout, writing $A_*,B_*$ for the resulting values of $A_1,B_1$. Define
$$
\begin{aligned}
 c_*&=(5x+16.45x^2-408x^3+\xi x+6.45v)/8.5,\\
 F(s)&=c_*+(A_*-\xi)s^2+B_*s^3-.364s-4.78s^3(1-s)^5\\
 &\qquad-2.46xs^4+251x^2s^2-4.3s^2(x-s^4),\\
 g(s)&=6.45s-251xs^2-20.1x(x-s^4)+4.3s^2 .
\end{aligned}
$$
Substitute (9) into (6), use $V\ge v$, and drop $5x^4+x^5\ge0$. Using $\sum_i u_i^4=x$ to cancel $\xi$ gives
$$
 t-1\ge c_*(8.5-\sum_i u_i^2)
 +\sum_i u_i^2\left(F(u_i)+g(u_i)P_i+20.1xP_i^2\right).\tag{10}
$$
We have $c_*\ge0$. The quadratic in parentheses is nonnegative by these two checks, for $L=x-s^4$:
- For $0\le s\le\sigma$, check $80.4xF(s)-g(s)^2\ge0$, then complete the square.
- For $\sigma\le s\le.67$, check $F(s)+g(s)L+20.1xL^2\ge0$ and $-g(s)-40.2xL\ge0$. The quadratic is decreasing up to $L$, and $P_i\le x-u_i^4$.

For reproducibility, all the polynomial checks in this step are exact. Expand each polynomial first in the basis $(x-l)^j(r-x)^{n-j}$ at its degree $n$ in $x$ on each of the four $x$ intervals in the table. The coefficients for $c_*$ are nonnegative. For each remaining coefficient, a polynomial in $s$, repeat the expansion on the indicated $s$ interval, bisecting recursively as needed (at most four rounds). All final coefficients are nonnegative. **FoldCert.lean** contains the explicit certificates; **FoldBudget.lean** sums (10), and **Final19.lean** combines the results. The contradiction proves $t\ge1$ without an equality classification.

