# Removing the two axes from the fourth moment

This is a **conditional** test for a regular bipartite host, not a uniform density improvement and not a solution of Green #12. The deterministic inequalities in §§1–3 are the Lean results. The illustrative probabilistic calculation in §4 is separate and not needed for the formal conclusions. All norms below are ordinary Euclidean operator norms, and traces are **not** divided by dimension.

## 1. Statement

Let $B$ be a square $0,1$ matrix with $N\ge1$ rows and columns, all row and column sums equal to $r>0$. Symmetry, a group, and transitivity are not required. Write
\[
 D=N/r,\qquad \eta=N/r^2,\qquad M=B-(r/N)J,
\]
where $J$ is all ones. The states are pairs $(x,a)$; an active state has $B_{xa}=1$. Define
\[
 T_{xa,yb}=\frac{N}{r^3} B_{xa}B_{yb}B_{xb}B_{ya},\qquad
 U_{xa,yb}=\frac{N}{r^3} B_{xa}B_{yb}
       (B_{xb}B_{ya}-[x=y]-[a=b]),\quad C=\operatorname{tr}(U^4).
\]
Inactive states contribute zero. The sign of the diagonal of $U$ on the active states is **negative**. The $x=y$ and $a=b$ corrections both count at such a state.

Let $L$ count labelled assignments $(x_i,a_i)_{i\in\mathbb Z/5}$ with $B_{x_i,a_{i+d}}=1$ for $d=0,1,2$. Repeated coordinates are allowed. Expanding the trace with offsets $-1,0,1$, then shifting the column indices, gives $\operatorname{tr}(T^5)=N^5 L/r^{15}$.

Take $s,u\ge0$ satisfying
\[
 \|M\|\le rs,\qquad
 \frac N{r^3}\max_a\|M[\{x:B_{xa}=1\},\{b:b\ne a\}]\|^2\le u.
\]
The second quantity only uses an $r$ by $(N-1)$ submatrix per column. The bound $u=Ds^2$ always works but can be far from optimal. In an additive Cayley host $B_{xa}=1_A(x+a)$, the punctured submatrices are identical up to permutation.

**Local criterion.** Assume $D\ge20$. If
\[
 (u+2s)(C-1+\tfrac{22}5\eta)\le\tfrac{143}{32}\eta,
 \tag{1}
\]
then
\[
 \boxed{\displaystyle \operatorname{tr}(T^5)\ge 1+\eta/32.} \tag{2}
\]
The general host statement is §3's matrix inequality, formally §1's $T$ written as the transfer of $W=DB$; the literal labelled statement in Lean is for $B_{xa}=1_A(x+a)$ on any finite abelian group. See `G12.Axis.local_raw`, `G12.green12_axis_local`, `LiteralAxis.comparison`.

**Degree criterion.** An alternative to both norm conditions and (1), still assuming $D\ge20$, is
\[
 \max_{B_{xa}=1}\frac N{r^3}\sum_{y,b}B_{xb}B_{ya}B_{yb}\le\frac98,
 \qquad C\le1+\frac{15}2\eta .
\]
Then (2) also holds (`G12.Axis.raw`). A separate wrapper `G12.green12_axis` records the ordinary non-strict Green inequality under these conditions.

## 2. A one-sided compression

For two real symmetric matrices $T,U$ of the same order suppose
\[
 -a I\preceq T,\quad 0\preceq T-U\preceq bI,
 \quad v^{\mathsf T}Tv=d,\quad \|v\|_2=1,\quad a,d\ge0 .
\]
Then
\[
 \operatorname{tr} T^5
 \ \ge\ d^5-a\{\operatorname{tr} U^4-(d-b)_+^4\}.
 \tag{3}
\]
Indeed in an orthonormal eigenbasis of $T$ with eigenvalues $\lambda_i$, the diagonal $z_i$ of $U$ satisfies $\lambda_i-b\le z_i\le\lambda_i$. Therefore $\lambda_i^5+a z_i^4\ge0$ for every $i$, and for an index with $\lambda_i\ge d$ the sum is at least $d^5+a(d-b)_+^4$. In that same basis, $z_i^4\le ((U^2)_{ii})^2\le(U^4)_{ii}$ by symmetry and sums of squares. Sum to get (3). No joint diagonalization or operator monotonicity of the fourth power is needed. This is `G12.Axis.downshift`.

On the active states $T-U=\eta(P_R+P_C)$ with $P_R$ and $P_C$ orthogonal projections averaging over the $r$ incident edges at the fixed row or column, respectively. These vanish on the inactive coordinates. Thus $b=2\eta$ works. We retain the principal contribution of the **original** $T$ and charge adverse modes only to $U$.

## 3. The spectral and degree bounds

Write $W=DB$, $\pi_{xa}=W_{xa}/N^2$, and $v_{xa}=\sqrt{\pi_{xa}}$. Then $\|v\|_2=1$ and
\[
 d=v^{\mathsf T}Tv=N^{-2}\sum_{x,y}g(x,y)^2,\qquad
 g(x,y)=N^{-1}\sum_a W_{xa}W_{ya}.
\]
The average of $g$ is 1 and $g(x,x)=D$. Thus
\[
 d-1\ge (D-1)^2/N\ge (9/10)\eta,
\]
using $D\ge20$ for the second inequality.

To prove $T\succeq -(u+2s)I$, take any unit vector $z$ on pairs. Write $Z_{xa}=v_{xa}z_{xa}$ and $R,C_0$ for its row and column sum vectors. Expanding $W=J+DM$ gives the exact identity
\[
 z^{\mathsf T}Tz
 =(\textstyle\sum Z_{xa})^2+2R^{\mathsf T}(DM) C_0+
       \operatorname{tr}\big((Z^{\mathsf T}DM)^2\big).
\]
By Cauchy and the row and column masses $1/N$, $\|R\|^2,\|C_0\|^2\le1/N$. Hence the cross term is at least $-2s$. Put $H=Z^{\mathsf T}DM$. The diagonal entries contribute squares to $\operatorname{tr}H^2$, so
\[
 \operatorname{tr}H^2\ge-\sum_a\sum_{b\ne a} H_{ab}^2
 \ge-u\sum_{x,a}z_{xa}^2=-u .
\]
Here $H_{ab}=\sqrt{N/r^3}\sum_x B_{xa}z_{xa}M_{xb}$; this is exactly why the apex $a$ may be omitted in the local norm. See `AxisLocal.lean` and `AxisFinal.lean`.

For the alternative test, let $h_{xa}=\sum_{yb}\pi_{yb}W_{xb}W_{ya}$. The rectangle bound $T+\operatorname{diag}(h)/3\succeq0$ is recalled in `Rect.lean`. To see it, sum over $x,y,a,b$ with weight $W_{xa}W_{xb}W_{ya}W_{yb}/N^4$. Let $A,B',C',D'$ be a test function on the four entries $xa,xb,ya,yb$ respectively, obtained from $z/\sqrt\pi$ on the support and zero elsewhere. The weighted sums of
\[
 (A+D'-B'-C')^2,\quad
 (A+B')(C'+D'),\quad
 (A+C')(B'+D')
\]
are all nonnegative: the latter two become sums of squares by fixing the columns or fixing the rows. Add the first sum to twice each of the other sums; symmetry gives four times the weighted sum of $A^2+3AD'$. Thus $a=3/8$ is admissible under the stated degree condition and
$(3/8)(15/2+22/5)=357/80\le143/32$.

Finally, $d^5\ge1+(9/2)\eta$ and $(d-2\eta)_+^4\ge1-(22/5)\eta$ by the tangents at 1. Substitute in (3) and use (1), or its degree substitute, to obtain (2).

## 4. A critical-scale illustration (not part of the Lean proof)

The signed fourth moment can remain bounded even when the uncorrected fourth moment diverges. For example, let $N$ tend to infinity through primes and put $G=\mathbb F_N$. Let the indicators $\xi_x$ of $A$ have **24-wise independent** Bernoulli law with marginal $p\sim cN^{-2/5}$ for fixed $c\ge1$. Here independence means independence on each set of at most 24 distinct indices. Then with probability tending to 1, $r=|A|\sim r_0=Np$ and the local criterion holds, with
\[
 s=o(\eta),\qquad u\le(1+o(1))\eta,\qquad
 C\le1+2c^{-5}+o(1).
 \tag{4}
\]
In particular $2c^{-5}<143/32$. The claim concerns applicability of this deterministic certificate, not a new optimal bound for random sets. One can take a uniformly random polynomial over $\mathbb F_N$ of degree at most 23 and test whether its value at $x$ lies in an interval of length $\lfloor cN^{3/5}\rfloor$; the independence follows by polynomial interpolation.

### Whole matrix

For each character $\chi$, $\mathbb E|\sum_x(\xi_x-p)\chi(x)|^{12}=O(r_0^6)$: each surviving term has at most six distinct indices since no index may occur just once, and a term with $j$ such indices has expectation $O(p^j)$. Union bound and Markov show the maximum over all $N$ characters is at most $N^{39/100}$ with probability tending to 1, since $1+18/5-12(39/100)<0$. This controls $|r-r_0|$ as well as the singular norm of $M$ by the finite Fourier basis (the plus in $x+a$ merely permutes frequencies). Thus $s=O(N^{-21/100})=o(\eta)$.

### Punctured local matrix

By translation we may take $a=0$. Use $Y_{ib}=\xi_i(\xi_{i+b}-p)$ for $b\ne0$, initially centering at $p$ rather than $r/N$. The replacement incurs a norm error at most $|p-r/N|\sqrt{Nr}=o(\sqrt r)$. The diagonal entries of $YY^{\mathsf T}$ are bounded by $r+Np^2=(1+o(1))r$. Let $X$ be its off-diagonal part. We show $\mathbb E\operatorname{tr}X^4=o(r_0^4)$, so $\|X\|=o(r_0)$ with probability tending to 1 and the claimed local bound follows.

Expanding this trace uses four row variables $i_j$ with cyclically adjacent rows distinct, and four variables $b_j\ne0$. The summand is
\[
 \prod_{j=0}^3 \xi_{i_j}
          (\xi_{i_j+b_j}-p)(\xi_{i_{j+1}+b_j}-p).
\]
For any configuration let $q$ be the rank of all equality equations between the 12 displayed labels, and let $h=12-$ (number of distinct labels). Classify configurations by the span of these equations. There are boundedly many classes, each with at most $N^{8-q}$ configurations and absolute expected summand $O(p^{12-h})$, vanishing if any centered label occurs only once. The rank of all 12 forms before identifications is 8, so $h\le4+q$. The exponent of $N$ per class is
$16/5-q+2h/5$, strictly less than $12/5$ for $q\ge5$. Rank zero vanishes. For $1\le q\le4$, the non-vanishing candidates have the following multiplicities, each pair listing $(h,\text{number of spans})$:

| $q$ | punctured Gram |
|---|---|
| 1,2 | none |
| 3 | (4,7), (5,2) |
| 4 | (4,2), (5,80), (6,31) |

These exponents are strictly smaller than $12/5$ as well. In particular it matters that $b_j=0$ is excluded.

### Signed fourth moment

On the $Nr$ active states let $V$ be the unscaled $0,1$ adjacency of opposite edges of rectangles with both rows and both columns distinct. Then $U=(N/r^3)(V-I)$ there and
\[
 C\le (N/r^3)^4(\operatorname{tr}V^4+6\operatorname{tr}V^2+Nr).
\]
The other two terms in the binomial expansion are nonpositive. Each row of $V$ contains at most $r^2$ ones, so the correction to the first term is $O(N^5/r^9)=o(1)$.

For $\operatorname{tr}V^4$, use the 12 forms $x_i+a_j$, $i-j\ne2\bmod4$. Adjacent rows and adjacent columns around the cycle must be distinct. Classify by the same rank $q$ and number of identifications $h$. Since the cube graph is connected and bipartite the forms have rank 7, so $h\le5+q$. With deterministic normalizer $(N/r_0^3)^4$, each class now contributes in expectation at most $O(N^{-q+2h/5})$, negligible for $q\ge4$. For lower positive ranks the counts are:

| $q$ | cube |
|---|---|
| 1 | (1,42), (2,4) |
| 2 | (2,599), (3,118), (4,2), (5,2) |
| 3 | (3,3493), (4,1039), (5,54), (6,27) |

Besides rank zero, only two rank-two classes contribute at order one. These impose $x_i=x_{i+2}$ and $a_i=a_{i+2}$ for $i=0$ or $1$ respectively. The rank-zero contribution in expectation is at most $(N/r_0^3)^4N^8p^{12}=1$; each exceptional contribution is at most $(N/r_0^3)^4N^6p^7=c^{-5}+o(1)$.

For concentration, each of these three exact classes consists of assignments with all remaining edge labels distinct on a simple bipartite graph of maximum degree 3: the cube or two four-cycles sharing an edge. For a pair of assignments from one class with exactly $j\ge1$ common labels, fix the first assignment and the matching of labels. The second assignment loses a number of free variables equal to at least the rank of those $j$ edge forms, strictly greater than $2j/5$. Indeed each nontrivial connected component on $v$ vertices contributes rank $v-1$, and has at most $3v/2$ edges if $v\ge3$, and just one edge if $v=2$. In the second moment the loss of powers of $p$ is only $p^{-j}$, so these overlaps contribute $o(1)$ after normalization. For no common labels the covariance is zero by 24-wise independence. Thus the three normalized contributions have variance $o(1)$. The nonnegative contributions from all other classes are negligible by Markov. Replacing $r_0$ by $r$ gives (4).

In contrast, just the configurations with one common row in the uncorrected fourth trace give
$\operatorname{tr}T^4\ge (N/r^3)^4Nr^4=N^5/r^8\to\infty$. The local matrix norm squared is at least $(r-1)(1-r/N)^2$ by testing a single supported row, so replacing $C$ by the full fourth trace in (1) would not certify this example.

### Reproducing the two small tables

Run `python3 axis_rank.py` (standard library, Python 3.8 or later). Starting from the zero span, append one independent difference of two forms, normalize by reduced row echelon form and deduplicate. Prune any span forcing a prohibited equality. Count the distinct label classes modulo each span, omitting a centered singleton in the Gram calculation. This lists every candidate since each span has a basis of differences and a forbidden equality cannot disappear on extension. The script also tests the description of the two exceptional rank-two spans. Arithmetic modulo 37 is exact for these decisions for all primes larger than 32: the differences have Euclidean norm at most 2, and every needed rank or membership decision involves at most five rows, including the one row being tested. The absolute value of every such integer minor is at most $2^5$ by Hadamard's bound.

