# Green #12: one binary winding bit

This is a **compressed** theorem, not the full Green
inequality. All fifteen weights must be identical. No density hypothesis is
imposed. The negative single-lane examples do not contradict the theorem:
it combines that lane with the zero lane. The binary hypothesis on the full
group (not just on the chosen character) is material to the Gram argument.

## Statement

Let G be a finite abelian group of exponent dividing two, N its cardinality,
$f:G\to[0,\infty)$ of uniform mean 1. Put $\mu_s=f(s)/N$, and let
$\chi:G\to\{-1,1\}$ be a nontrivial character. With $V_{s,z}=
\sqrt{\mu_s}f(s+z)/\sqrt N$, $J=\mathrm{diag}(\chi)$, define
$M_0=VV^\top,\ M_\chi=VJV^\top$. Then

$$
\mathrm{tr}\,M_0^5+\mathrm{tr}\,M_\chi^5\ \ge\ 1.
$$

Equivalently, choosing independent uniform $s_i,z_i$, $i\in\mathbb Z/5$,
the expectation of
$$
2\mathbf 1_{\{\sum_i z_i\in\ker\chi\}}
\prod_i f(s_i) f(s_i+z_i) f(s_{i+1}+z_i)
$$
is at least 1. Indeed $1+\prod_i\chi(z_i)$ is the displayed indicator
times two. These are rung labels $s_i=x_i+y_i$ and increments
$z_i=y_{i+1}-y_i$; the original graph requires the stricter constraint
$\sum_i z_i=0$ and multiplier N. Thus this statement alone does not
settle Green except when the kernel is trivial.

## Rank-two separation

Let $u=(\sqrt{\mu_s})_s$ and $e=N^{-1/2}\mathbf1$. Write $a_0=u^\top Ju$.
Choose $\sigma=\pm1$ with $a=\sigma a_0=|a_0|$; $q=\sigma Ju$, and
$u_\pm=(u\pm q)/2$. Then $u^\top q=a$, $0\le a\le1$ and
$\|u_\pm\|^2=(1\pm a)/2$. The columns $e,Je$ are orthonormal, since
$\sum_z\chi(z)=0$. Translation of the summation variable gives
$Ve=u,\ VJe=a_0Ju=a q$. For
$W=V-u e^\top-a q(Je)^\top$, both $We,WJe$ vanish. Thus, putting
$A=WW^\top$, $\Pi=uu^\top$, $Q=qq^\top$, one has exactly
$$
M_0=A+\Pi+a^2 Q,\qquad
M_\chi=WJW^\top+a(uq^\top+qu^\top).
$$
In particular $A$ and $A+WJW^\top$ are PSD. The sign choice is only on
the **row** vector $q$; $J$ on columns and $M_\chi$ never change sign.

Let $P(X)=(X+JXJ)/2$. Substituting $z\mapsto z+s+t$ interchanges
$f(s+z),f(t+z)$ and multiplies $\chi(z)$ by $\chi(s)\chi(t)$; hence
$P(M_\chi)=M_\chi$. Also $P(\Pi)=P(Q)=u_+u_+^\top+u_-u_-^\top$, and
$uq^\top+qu^\top=2u_+u_+^\top-2u_-u_-^\top$ is pinched. Consequently
$$
B=P(A)+2a u_-u_-^\top\succeq0,\qquad M_\chi+B\succeq0.
$$
With $D=A+a^2Q$, $\beta=2a-a^2$ and $C=D+\beta\Pi$, one has
$0\le\beta\le1$, $P(C)=B+2a u_+u_+^\top$.

## Fifth traces

For real symmetric $R$ and PSD $D$, the odd coefficients of
$\mathrm{tr}(tD+R)^5$ are nonnegative: they are
$\mathrm{tr} D^5$, $5\mathrm{tr}(D^3R^2+D^2RDR)$ and
$5\mathrm{tr}(DR^4)$, each a sum of traces of positive quadratic forms
after cyclic permutation. If R is PSD as well, the remaining coefficients
are nonnegative by exchanging R,D. This gives PSD trace superadditivity.
The odd-coefficient fact also yields
$\mathrm{tr}(D+R)^5+\mathrm{tr}(D-R)^5\ge 2\mathrm{tr}D^5$. Substituting
$D=X-Y\succeq0,\ R=X+Y$ gives monotonicity of the fifth trace on
**all** real symmetric matrices. Substituting $D=P(C),R=C-P(C)$ gives
$\mathrm{tr}P(C)^5\le \mathrm{tr}C^5$, since $D-R=JCJ$.

These imply
$$
\begin{aligned}
\mathrm{tr} M_0^5+\mathrm{tr} M_\chi^5
&\ge (\mathrm{tr} M_0^5-\mathrm{tr} C^5)
 +(\mathrm{tr} P(C)^5-\mathrm{tr}B^5)\\
&\ge 1-\beta^5+5(1-\beta^4)a^4+[a(1+a)]^5.
\end{aligned}
$$
For the first gain keep just powers 5,4 of $\Pi$ in
$\mathrm{tr}(D+t\Pi)^5$ between $t=\beta,1$; $\Pi^4=\Pi$ and
$\mathrm{tr}(D\Pi)=u^\top Du\ge a^2(u^\top q)^2=a^4$.
For the second use PSD superadditivity and the single eigenvalue
$2a\|u_+\|^2=a(1+a)$.

Finally the lower bound minus 1 equals exactly
$$
a^4\sum_{j=0}^8 c_j a^j (1-a)^{8-j},
\qquad (c_j)=(5,9,8,69,160,230,231,132,31).
$$
No division by $a$, $1-a$, or the mass of a class was made: this works
unchanged at $a=0$ (bound 1) and $a=1$ (bound 32).

## Why this is not the simultaneous theorem

For each nontrivial character the argument spends a pinched version of
the **same** residual Gram $M_0-\Pi$. Adding separate bounds would spend
that residual multiple times. The projectors removing $Je$ are
orthogonal for different characters, but the remaining $W$ spaces overlap
in codimension two, and the row-side pinchings are not orthogonal to one
another. In particular every diagonal matrix survives every pinching.
One needs a joint estimate for the *actual negative eigenvalues* or a
lower bound recovering positive contributions across lanes, not just an
average of these individual lower bounds.

