# A local four-cycle enhancement for order at most 480

Partial theorem, 2026-12-15. See formal/G12/Rect.lean and BigTrace.lean for the large-moment setup; $W$ is now a square $(N,m)$-regular host with values $0,C=N/m$ and $q=1/m$, $1\le m\le N/7$, $N\le480$. We will show $t(H,W)>1$. This includes the additive host without using Fourier structure; higher densities in the additive case use Final.lean separately.

## Extra local four-cycles

Fix a rung $(a_0,b_0)$ with weight $C$. On the $m$ neighbors of $b_0$ and $m$ neighbors of $a_0$ put uniform probability laws, selecting $a,b$ respectively. Write $h=\mathbb E W(a,b)$ locally, and
$$
g(a,c)=\mathbb E_b W(a,b)W(c,b),\qquad K=\mathbb E_{a,c}g(a,c)^2 .
$$
Both row $a_0$ and column $b_0$ in this local matrix are identically $C$. Thus
$$\mathbb E g=\mathbb E_b(\mathbb E_a W(a,b))^2\ge h^2+q(C-h)^2,$$
by retaining only the $b_0$ summand of the variance. On row $a_0$ of $g$ the mean is $Ch$, and $g(a_0,a_0)=C^2$. Consequently
$$\mathbb E_c(g(a_0,c)-h^2)^2\ge h^2(C-h)^2+q C^2(C-h)^2.$$
In $\mathbb E(g-h^2)^2$, retain the union of row and column $a_0$, subtracting $q^2(C^2-h^2)^2$ for their intersection. Add $2h^2\mathbb E g-h^4$ and simplify to obtain
$$K\ge h^4+(4q-2q^2)h^2(C-h)^2+q^2(C-h)^4.$$

## Local scalar simplification

The square $(h^2-3q(C-h)^2)^2\ge0$ yields
$$9K\ge4h^4+h^2[4h^2+q(42-18q)(C-h)^2].$$
The bracket is at least $C^2-125/4$. Indeed if $q\ge1/9$, then $q(42-18q)\ge2$, and $4h^2+2(C-h)^2\ge C^2$. Otherwise $q(42-18q)\ge40q\ge C/12$. Complete the square:
$$4h^2+\frac C{12}(C-h)^2\ge \frac{4C^3}{48+C}\ge C^2-125/4.$$
For the latter, $10(48+C)$ times the gap is $125-(575/2)t+420t^2+30t^3>0$ with $t=C-10\ge-3$, by replacing $420$ by $330$ and dropping the cubic. Thus
$$9K-C^2 h^2\ge4 h^4-\tfrac{125}{4}h^2.$$

## Global trace

Write $y=\mathbb E_\pi h$. For the full host let $r(a,c)=\mathbb E_b W(a,b)W(c,b)$ under uniform measure. Then $\mathbb E r=1$, $y=\mathbb E r^2$, $r(a,a)=C$. Retaining the diagonal of its variance gives $y\ge1+(C-1)^2/N\ge43/40$.

Use the large-moment trace expansion before substituting the local bounds, with $T^2(i,i)\le C^2\pi_i h_i$ and $T^3(i,i)=\pi_i K_i$. Then
$$108\operatorname{tr}T^5\ge100y^5 +640y^3(m_2-y^2)-120y^2(m_3-y^3)+4m_6-(125/4)m_4.$$
After subtracting first-order tangents of the moments about $h=y$, write $r=h/y$. The remainder divided by $y^5(r-1)^2$ is
$$400-120r+4y(r^4+2r^3+3r^2+4r+5)-\frac{125}{4y}(r^2+2r+3)>0.$$
Use $y\ge1$, $8r^3\ge150r-250$, $16.5r\le8.25(r^2+1)$, and $4r^4-27.5r^2\ge-27.5^2/16$. Finally $y^4(100y+4y^2-125/4)>108$ at $43/40$ and increases above it. This proves the stated bound.
