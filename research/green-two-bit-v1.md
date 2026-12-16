# Joint winding control for a binary rank-two quotient

**A Lean-checked joint inequality with an independent integer check. This does not prove unrestricted Green #12.**

Let $G$ be any finite abelian group admitting a surjective homomorphism
$\pi:G\to\mathbb F_2^2$. Equivalently, its dual contains two independent
characters of order two, or $\dim_{\mathbb F_2}G/2G\ge2$. No splitting
is assumed (for example $(\mathbb Z/4)^2$ with reduction mod 2 qualifies).
Let $f:G\to[0,\infty)$ have uniform mean one. Then
$$
 \boxed{4\mathbb E_{s,z\in G^5}\,
 {\bf1}_{\pi(\sum_i z_i)=0}
 \prod_{i=0}^4 f(s_i)f(s_i+z_i)f(s_{i+1}-z_i)\ \ge\ 1.} \tag{1}
$$
Both vectors are independent uniform; indices are cyclic. These are the
same fifteen factors with identical weights and no pointwise cap. The
four out front is the inverse probability of the winding event. In
particular, with $f=|G|1_A/|A|$ for nonempty $A$ this is a statement about
honest sets. It only imposes two winding bits; for the original problem
one needs $\sum z_i=0$ in $G$. If $\ker\pi$ is trivial, writing
$z_i=y_{i+1}-y_i$ and $s_i=x_i+y_i$ recovers exactly the pattern of
shifts $0,\pm1$, or $0,1,2$ by relabeling. Every closed $(s,z)$ has
$|G|$ lifts since $y_0$ is free. Thus the full-closure normalization
would be $|G|^5 L/|A|^{15}$ where $L$ counts labeled ten-tuples.
A nontrivial kernel does **not** let us assert full closure.

The proof is independent of the previous one-bit result. All decimal
constants in inequalities are exact rationals. To simplify support issues
we may assume $f>0$ by replacing $f$ with $(1-\epsilon)f+\epsilon$ and
using continuity of (1). Throughout, $\int$ and convolution on $G$ have
uniform probability normalization. Other expectations use independent
samples from $\mu(s)=f(s)/|G|$.

## 1. A shared tangent rather than a product of parity estimates

Write $g=f*f$, so $S+T$ has density $g$ for independent $\mu$-samples
$S,T$. For each of the three nontrivial characters $\chi$ of the quotient
(pulled back to $G$), write
$$
 U_\chi(s,t)=\frac{\mathbb E_{z\ {\rm uniform}}
              f(s+z)f(t-z)\chi(z)}{g(s+t)}.
$$
This is real symmetric with absolute value at most one. For each character
choose $c=\pm\chi$ so $u=\mathbb E_\mu c\ge0$; choices may be independent.
With $h=(fc)*f$ and $t_0=h/g$ one has $U_\chi(S,T)=c(S)t_0(S+T)$
and $t_0(S+T)=\mathbb E[c(S)\mid S+T]$. Since $c(S)c(T)=\chi(S+T)$,
$t_0$ vanishes on $\chi=-1$ by swapping $S,T$.

For five samples $S_i$ let
$$
 B=1+\sum_{\chi\ne 1}\prod_i U_\chi(S_i,S_{i+1}).
$$
Conditionally on the $S_i$, take independent increments with laws
proportional to $f(S_i+z_i)f(S_{i+1}-z_i)$. Character orthogonality gives
$B=4\Pr(\pi(\sum z_i)=0\mid S)$, hence $B\ge0$, and the left side
$\mathcal T$ of (1) equals $\mathbb E B\prod_i g(S_i+S_{i+1})$.
In particular, if the five quotient labels affinely span
$\mathbb F_2^2$, every nontrivial character changes sign on some edge,
so $B=1$. We do **not** assume independence of the three winding tests.

Put $\tau=\min(g,8)$, $L=\int g\log\tau$. Operators act on $L^2(\mu)$,
and $U^k(s,t)$ denotes the kernel of the operator power, *not* entrywise.
For each $\chi\ne1$, suppress its subscript and write
$$
 T_5=\operatorname{tr}U^5,\quad W(S,T)=U(S,T)U^4(S,T),\quad
 V=\mathbb E W(S,T)\log\tau(S+T),\quad
 F_\chi=L+3(T_5/5+V).
$$
Thus $\mathbb E W=T_5$ and $\mathbb E(B\mid S_0,S_1)=1+\sum_\chi W_\chi$.
Retain the product of all clipped terms as well as each product with
one tail $g-\tau$ and four clipped terms. Since
$\prod_i\tau_i\ge1+\sum_i\log\tau_i$, we obtain
$$
 \frac{\mathcal T-1}{5}\ \ge\ \frac13\sum_{\chi\ne1}F_\chi+J,
 \qquad J=\mathbb E B\,(g-\tau)(S_0+S_1)\prod_{i=1}^4\tau(S_i+S_{i+1})
 \ge0. \tag{2}
$$
We will show $F_\chi+J\ge0$ **for each character**, which proves (1).
The same joint quantity $J$ is available in each inequality because
the three inequalities are averaged.

## 2. Spectral data and two lower bounds for a fixed character

Let
$$
 p=(1+u)/2,\quad q=(1-u)/2,\quad m=(1+u^2)/2,\quad
 r=\mathbb E U(S,T)^2=\int gt_0^2.
$$
The two color masses are $p,q$ and their agreement has probability
$m$. Since $\int gt_0=u$ and $|t_0|\le1$ on that event and is zero
off it, $u^2\le mr$ and $r\le m$.
The integrals of $U$ on the two blocks are $(r+u)/2,(r-u)/2$:
their sum is $r$ by conditional expectation and difference $u$.
Rayleigh on normalized block indicators supplies a leading positive
eigenvalue at least $(r+u)/(1+u)$ on the first block if that is positive,
and likewise at least $(r-u)_+/(1-u)$ on the second. Let $h_1\ge h_2$
be the sorted positive maxima (zero on any block without one).
The first lower bound dominates the second since $r\le1$. By the block
Hilbert-Schmidt bounds we have
$$
 (r+u)/(1+u)\le h_1\le p,\qquad
 (r-u)_+/(1-u)\le h_2\le\min(q,h_1),\qquad
 S=r-h_1^2-h_2^2\ge0.
$$
Write
$$
 T=h_1^5+h_2^5-S^{5/2},\quad A=h_1^8+h_2^8+S^4,
 \quad Z=p\max(h_1^2,S).
$$
The remaining eigenvalues have squared sum $S$, so $T_5\ge T$ and
$\mathbb E W^2\le\operatorname{tr}U^8\le A$. Also $|W|\le Z$, since
each row of $U$ has squared norm at most $p$ and
$\|U\|_{\rm op}^2\le\max(h_1^2,S)$; apply this to
$U^4(s,t)=\langle U(s,\cdot),U^2U(t,\cdot)\rangle$.
Let $E$ denote the event $\chi(S+T)=1$. For **any** $\alpha\ge0$,
$$
 \mathbb E(W-\alpha1_E)^2\le A-2\alpha T+\alpha^2m=:A_\alpha. \tag{3}
$$

Take $w=1+u^2\chi$, $I=u^4/2$, $D=L-I$, and
$$
 H=g\log(\tau/w)-g+w\ge0 .
$$
Below cutoff this is ordinary relative entropy pointwise; above cutoff
$8/w\ge4>e$. The uniform mean of $w$ is one. Also
$\int g\log w=\frac12[(1+u^2)\log(1+u^2)+(1-u^2)\log(1-u^2)]\ge I$
(by twice differentiating). Thus $0\le\int H\le D$, and since both
$g,w$ give the even sums mass $m$, $\int_{\chi=1}g\log(\tau/w)\ge0$.

**Cauchy bound.** On even sums,
$g\log^2(\tau/w)\le cH$ where $c=4.2$ for $u\le.5$ and $c=5.1$ otherwise.
Indeed for $y=\log(\tau/w)\le0$ use $y-1+e^{-y}\ge y^2/2$.
For $0\le y\le y_*=\log(8/w)$,
$y^2/(y-1+e^{-y})$ is increasing (write the reciprocal as
$\int_0^1(1-t)e^{-ty}dt$). At and above the cutoff it suffices
to bound $y_*^2/(y_*-1)$, maximized at an endpoint of $[1.8,2.1]$
for $u\le.5$, or $[1.38,2.1]$ otherwise. Now
$$
 V\ge T_5\log(1+u^2)-\sqrt{cD A_\alpha}
$$
by subtracting $\alpha1_E$ in the residual. Completing the square in
$\sqrt D$ gives, with $a=1/5+\log(1+u^2)$,
$$
 F_\chi\ \ge\ I+3aT-\tfrac94c A_\alpha . \tag{4}
$$

**Entropy bound.** For $0<\beta\le1$ require
$$
 \beta-3Z\ \ge\ .34(1+u^2)(\beta+3\alpha). \tag{5}
$$
Set $\rho=\beta+3W,\ \rho_0=\beta+3\alpha1_E$. On even sums
$\rho/\rho_0\ge.34(1+u^2)\ge ew/8$; on odd sums it equals 1.
Consequently
$$
 \rho\log\frac{\tau\rho}{w\rho_0}\ge\rho-\rho_0 w/g .
$$
Below cutoff use $\log x\ge1-1/x$, above cutoff use
$\tau\rho/(w\rho_0)\ge e$. On averaging, $\mathbb E(\rho_0 w/g)=
\mathbb E\rho_0$ since $\rho_0$ depends only on the parity of the sum.
Use $x\log x-x+1\le.68(x-1)^2$ for $x\ge.34$ (the quotient is
decreasing by the integral Taylor remainder and its value at $.34$
is less than $.674$). Therefore
$$
 \mathbb E \rho\log(\tau/w)\ge
 -\mathbb E[\rho\log(\rho/\rho_0)-\rho+\rho_0]
 \ge -6.12 A_\alpha/\beta.
$$
This yields
$$
 F_\chi\ge I+(1-\beta)D+3aT-(6.12/\beta)A_\alpha. \tag{6}
$$
In (4),(6) the coefficients of $A_\alpha$ may always be rounded upward.

## 3. Fractional root filtering buys the joint tail

We claim, when $u\le.25$ and $.57\le\beta\le1$, that
$$
 (1-\beta)D+J\ge(1-\beta)P,\qquad
 P=\min\big\{.014,\big(.84r-2u^2-u^4\big)_+/13.3\big\}. \tag{7}
$$
It is enough to consider $D\le.014$, so $L\le.014+.25^4/2<.016$.
Since the previous entropy lower bound holds for all three biases, each
is at most $.425$ ($.425^4/2>.016$).

For fixed endpoints $S_0=s,S_1=t$, the probability over the remaining
three roots that the five quotient colors span the affine plane is at
least $d=.32$. In fact it suffices to span using only $s$ and the three free points,
ignoring $t$. Let
$P_1,P_2,P_3$ be the masses of the three lines through the color of $s$, $p_0=(P_1+P_2+P_3-1)/2$ its own mass. The required probability is
$1-\sum_i P_i^3+2p_0^3$. Taking $P_1$ to correspond to the chosen
character, increase these three masses along a straight segment to
$(.625,.7125,.7125)$. At both ends and hence on the segment
$0\le p_0\le P_i$, so the partial derivatives $-3(P_i^2-p_0^2)$ are
nonpositive. At the final point the probability is $.32185546875$.

Write $D_-=\int_{g<w} H$, $D_+=\int_{g\ge w}H$, so $D_-+D_+\le D$.
Let $j=(\log(w/g))_+$ and let $\Phi$ be the inverse on $[0,\infty)$
of $y\mapsto e^y-1-y$. Then
$$
 j_s=\mathbb E_T [e^{j(s+T)}-1-j(s+T)],\quad
 \mathbb E_S j_S=D_-,\qquad
 \theta_s=(1-1.25j_s)_+,\quad \nu=f\theta .
$$
The removed mass $b=\int(f-\nu)$ satisfies $b\le1.25D_-$, and the filter
has a useful exponential upper bound. Indeed $1-2/y\le.4(y-1-\log y)$ for $y>0$: use
$\log y\le\log3+(y-3)/3\le.1+y/3$ and AM–GM.
Apply this with $y=e^{\Phi(j_s/d)}$ to see
$\theta_s\le 2e^{-\Phi(j_s/d)}$ by $.4/d=1.25$. The stated removed
mass bound follows directly from $1-\theta_s\le1.25j_s$; note $b\le.0175$.

Let
$$
 R=\mathbb E_{S,T}\theta_S\theta_T(g-\tau)(S+T).
$$
Conditional on the spanning event and fixed endpoints $s,t$, Jensen
bounds the expected $j$ on the outer incident edges by
$\Phi(j_s/d),\Phi(j_t/d)$ respectively, since $e^y-1-y$ is
nonnegative and convex. On the two inner edges the bounds are
$\Phi(D_-/d)\le\sqrt{2D/d}$. On the event $B=1$, and each clipped
factor is at least $(15/16)e^{-j}$. Jensen for the product via the
exponential thus gives
$$
 J\ge \frac d4(15/16)^4 e^{-2\sqrt{2D/d}}R \ge .033R .
$$
For the last inequality $2\sqrt{.028/.32}<.60$ and $e^{.6}<1.83$.

It remains to quantify the signed energy retained. For
$\delta=\int g\tau-1$ one has
$$
 \delta\le u^4+2.2D_-+7D_+,\qquad
 \int(w-g)_+^2\le 2.2D_- .
$$
Indeed $\int gw=\int w^2=1+u^4$. For $g\le w$, use
$(w-g)^2\le 2w H$; for $w\le g\le8$ use
$(g-w)^2\le 2(2w+g)H/3\le7H$, the integral Taylor remainder with
Jensen on the reciprocal. For $g>8$ use $g\tau-2wg+w^2\le7H$ since
$\log(8/w)>2$ and $15/16\le w\le17/16$.

Let $g_0=\nu*\nu,\ h_0=(\nu c)*\nu$. Since $0\le g_0\le g$,
$\int g_0^2\le\int g_0g\le1+\delta+R$. Also
$$
 \int h_0^2\le2(u+b)^2+\int g_0^2-(1-b)^4.
$$
For a direct proof put $K(x)=\int_y\nu(y)\nu(y+x)$.
Expanding squares and regrouping by the difference between the two
first summands gives $\int h_0^2=\int\chi K^2$ and
$\int g_0^2=\int K^2$, while $\int K=(1-b)^2$ and
$\int\chi K=(\int\nu c)^2\le(u+b)^2$. Expand $K^2$ around
$(1-b)^2$ and bound $\chi(K-(1-b)^2)^2\le(K-(1-b)^2)^2$.

Furthermore $\int |h-h_0|\le2pb$: both vanish on odd sums, and
$1-\theta_S\theta_T\le(1-\theta_S)+(1-\theta_T)$ costs at most $2pb$
on same-color pairs. For $Y=\int t_0^2$ one has
$Y-r\le\int(w-g)_+t_0^2\le\sqrt{2.2D_-Y}\le Y/8+4.4D_-$,
using $w\ge1$ on even sums. Thus
$$
 1.4(r-2pb)\le1.4\int h_0t_0\le\int h_0^2+.49 Y.
$$
Using $Y\le8r/7+(176/35)D_-$,
$$
 .84r-2u^2-u^4\le R+7D_++4.664D_-+(4u+2b+4+2.8p)b
 \le R+13.3D .
$$
The last coefficient bound is $4.664+1.25(1+.035+4+2.8\cdot.625)
=13.14525$. As $.033\cdot13.3>.43$, (7) follows.

## 4. Real scalar certificate

Use (4) or (5)–(7). In the latter case put $P=0$ if $u>.25$.
It suffices to find $\alpha\ge0$ and one admissible row in this table
such that
$$
 I+M+3aT-\Gamma (A-2\alpha T+\alpha^2m)\ge0. \tag{8}
$$

| test | condition | $M$ | $\Gamma$ |
|---|---|---|---|
| Cauchy | none | $0$ | $9.45$ if $u\le.5$, else $11.48$ |
| $\beta=.57$ | (5) | $.43P$ | $10.74$ |
| $\beta=.70$ | (5) | $.30P$ | $8.75$ |
| $\beta=.85$ | (5) | $.15P$ | $7.20$ |
| $\beta=1$ | (5) | $0$ | $6.12$ |

If $r\le.001$ then $u^2\le r$, $Z\le r$. Take $\alpha=0,\beta=.57$,
satisfying (5). Since $T\ge-r^{5/2}$, $3a\le.603$ and $A\le r^4$,
the total possible loss is at most $.020r^2$. If $u^2\ge r/4$ use
$I\ge r^2/32$; otherwise $P\ge.025r$. This handles zero as well.

The accompanying **check_two_parity.py** verifies the remaining region by
exact integer arithmetic only. Here are details of why its tests suffice.
The scale $K=10^8$ is for $u,r,h_1$. For a box
$[a,b]\times[c,d]\times[e,f]$ in these variables (in this paragraph
the letters have local meanings), all lower bounds are rounded down,
all upper bounds up. In particular $h_1$ is bounded below by the larger
of $e$ and $(a+c)/(1+a)$ and $h_2$ by $(c-b)_+/(1-b)$, using $r\le1$.
The latter lower bound is set to zero when $b=1$. The upper bounds for
each eigenvalue use $r$ minus the square of the other lower bound, and
the above block caps. Empty boxes are discarded only by these necessary
conditions or $u^2\le mr,\ r\le m$. Use $S_{\max}$ from the upper $r$
and both lower eigenvalues. The value of $\alpha$ is a nonnegative choice
on the box, not an extra constraint. Condition (5) uses upper bounds on
both $Z$ and $1+u^2$.

Expand (8) as the sum of $I+M-\Gamma\alpha^2m$, two terms
$x^5(C-\Gamma x^3)$ at the two positive eigenvalues, and
$-C S^{5/2}-\Gamma S^4$, with $C=3a_{\rm log}+2\Gamma\alpha$
where $a_{\rm log}=1/5+\log(1+u^2)$. In the positive-eigenvalue terms
use $\log(1+u^2)\ge a^2/(1+a^2)$; in the negative part use the upper
bound $b^2$. The polynomial $x^5(C-\Gamma x^3)$ attains its minimum
on any nonnegative interval at an endpoint, since its derivative
$x^4(5C-8\Gamma x^3)$ changes only from positive to negative.
Thus the checker takes two endpoint minima and uses $S_{\max}$ in
the last term. The final comparison is multiplied by $100K^8$.
The three initial boxes cover the whole remaining region by the caps
on $m$ and $p$. Bisection is exhaustive, with both children containing
their shared boundary. The run closes 5,708 leaves including 1,659
empty boxes, maximum depth 25. This completes the paper argument for
(1).

Elementary logarithm constants used above may be checked without floating
point: at positive rational $x\le2.1$ truncate $e^x$ through degree 12
and use the geometric upper remainder
$(x^{13}/13!)/(1-x/14)$. In particular $e<2.72$, $e^{1.38}<4$,
$e^{1.8}<6.4$, $e^{2.1}>8$, $e^2<128/17$, $e^{1.1}>3$ and
$e^{1.075}<1/.34$ (which implies the KL quotient at $.34$ is below
$.68$; use $1.078$ instead for the displayed $.674$ bound).

