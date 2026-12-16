# Surjective-difference pencils and a three-row decoder

**Partial Green #12 result.** All groups and all fifteen incidences below are literal, without a density bound. There is a structural assumption on the slopes. This extends the adjacent-live-row method for scalar finite-field shears. The triple pivot replaces a projective code using two scalars and needs no field structure on any of the three groups.

Let $U,V,W$ be arbitrary finite abelian groups, $k=|U|$, $w=|W|$, and let $g:U\to W$ be arbitrary. For each $s\in U$ let $B_s:V\to W$ be additive. Assume
$$
 B_s-B_t:V\longrightarrow W \ \text{is surjective whenever }s\ne t.
 \tag{SD}
$$
Use $G=U\times V\times W$ and
$$
 A=\{(s,v,B_s v+g(s)):s\in U,v\in V\}.
$$
Then the number $L$ of labeled solutions to $x_i+y_{i+j}\in A$, $i=0,\dots,4$, $j=0,1,2$ (all repetitions allowed), satisfies
$$
 \boxed{\frac{|G|^5 L}{|A|^{15}}\ \ge\ 1+\frac{4(w-1)}{k^2}.}
 \tag{1}
$$

For example, take $V$ the additive group of $\mathbf F_{q^n}$, $W$ any quotient of it with projection $\pi$, $|U|\le q^n$ and **any injection** $\beta:U\hookrightarrow \mathbf F_{q^n}$; set $B_s(v)=\pi(\beta(s)v)$. There is no additive requirement on $\beta$ or $g$. The theorem also includes groups of non-prime exponent: e.g., $V=W=(\mathbb Z/p^a)^n$ with $a>1$. Lift the entries of the $n$-by-$n$ multiplication matrices of the field $\mathbf F_{p^n}$ in any fixed basis arbitrarily modulo $p^a$. The differences are invertible modulo $p$, hence modulo $p^a$. One can compose with an arbitrary quotient to obtain further examples. In both families $1/w$ can be arbitrarily small. When the output is a field and $w$ much larger than $k$, the bound can be very non-tight, which is not needed for (1).

## Count and pricing

Shift all column indices so each row sees $i-1,i,i+1$ cyclically. Fix the five row labels $a_i$ and five column labels $c_i$ in $U$. The inner conditions with $v_i,v'_j\in V$ and $z_i,z'_j\in W$ are
$$
 z_i+z'_j-B_{a_i+c_j}(v_i+v'_j)=g(a_i+c_j).
$$
Call the additive map on the left $L_{a,c}$ and right side $b$. Under independent uniform inner labels let $P(a,c)=w^{15}\Pr[L_{a,c}=b]$. Then the desired ratio is exactly $\mathbb E_{a,c}P(a,c)$. Use additive notation on dual groups, so the zero character takes the value 1. A stress assigns a character of $W$ to each edge, with both these characters and their pullbacks under $B_{a_i+c_j}$ summing to zero at every vertex. These are exactly the characters of $W^{15}$ trivial on the image of $L_{a,c}$. By finite character orthogonality,
$$
 P(a,c)=\sum_{\text{stresses }\lambda}\lambda(-b).
$$
Call a tuple bad if some stress has $\lambda(b)\ne1$. A nonbad tuple contributes precisely the number of stresses. Bad tuples cost at most one relative to the baseline of one because $P\ge0$.

Write $d_i,p_i,q_i$ for the characters on $(i,i),(i,i+1),(i+1,i)$ respectively, and $M_{ij}=B_{a_i+c_j}^*$ for the dual map. The four balances are
$$
\begin{aligned}
 d_i+p_i+q_{i-1}&=0, & d_i+q_i+p_{i-1}&=0,\\
 M_{ii}d_i+M_{i,i+1}p_i+M_{i,i-1}q_{i-1}&=0, &
 M_{ii}d_i+M_{i+1,i}q_i+M_{i-1,i}p_{i-1}&=0.
\end{aligned}
$$
In particular
$$
\begin{aligned}
 (M_{i,i+1}-M_{ii})p_i&=(M_{ii}-M_{i,i-1})q_{i-1},\\
 (M_{i+1,i}-M_{ii})q_i&=(M_{ii}-M_{i-1,i})p_{i-1}.
\end{aligned}\tag{2}
$$
By (SD), a difference within a row or column is injective if the corresponding other labels differ.

## Motion

Call row $i$ live if $p_i\ne0$ and $c_{i+1}\ne c_i$. By (2) this is equivalent to $q_{i-1}\ne0$ and $c_{i-1}\ne c_i$. A nonlive row has phase one for every function of the labels: any nonzero off-diagonal character is applied at the same pair of labels as the diagonal character, then use row balance.

If every pair of adjacent live rows has equal row labels, then the live rows have at most two distinct row labels, since an independent set on the pentagon has size at most two. Write these labels $x,y$, repeating one or choosing arbitrary ones if necessary. For every column label $z$ one can choose $v'_z,z'_z$ so that
$$
 z'_z-B_{u+z}v'_z=g(u+z) \quad(u=x,y).
$$
Indeed subtract the two equations and use (SD). Taking row variables zero realizes the desired entries on live rows; nonlive rows have phase one regardless. Thus no stress with nontrivial phase can have this property.

Consequently such a stress has some adjacent live rows with distinct row labels. At their joining index $i$ one has $p_i,q_i\ne0$ and both $a_{i+1}\ne a_i$, $c_{i+1}\ne c_i$. Both sides of each equality in (2) are nonzero, so the same property holds at $i-1$. Iterating yields
$$
 p_i,q_i\ne0,\qquad a_{i+1}\ne a_i,\qquad c_{i+1}\ne c_i\quad\text{for all }i. \tag{3}
$$

## The pivot and the decoder

Fix the columns $c$. If any bad tuple exists, (3) permits **one choice depending only on these columns** of an index $i$ with $c_{i-1}\ne c_{i+1}$: otherwise $c$ has period two on an odd cycle, hence is constant. Then $d_i\ne0$, since if it vanished, $p_i=-q_{i-1}$ and the weighted row equation would contradict (SD). It follows that $a_{i-1}\ne a_{i+1}$, since otherwise the two column balances imply $(M_{ii}-M_{i+1,i})d_i=0$ and (3) forces $d_i=0$.

For each bad row tuple choose one adverse stress. Store the three row labels
$$
 a_{i-1},a_i,a_{i+1}\qquad\text{and the single nonzero character }q_{i-1}.
$$
The first equation in (2) recovers $p_i$, hence row balance recovers $d_i$. Now the two column balances recover $q_i$ from
$$
 (M_{i+1,i}-M_{i-1,i})q_i=(M_{i-1,i}-M_{ii})d_i,
$$
using the distinct endpoints just proved. Given $a_i,a_{i+1},p_i,q_i$, the next row equations recover $p_{i+1},d_{i+1}$, then column balance gives $q_{i+1}$. The second equation of (2) at $i+1$ recovers $a_{i+2}$, since its coefficient character $q_{i+1}\ne0$ and distinct possible row labels would have injective pullback difference. Iterate. Only uniqueness on codes that occur is needed. Thus at most $k^3(w-1)$ bad row tuples occur per column tuple.

## Payment

Whenever $a_i=a_{i+1}$ and $c_i=c_{i+1}$, this tuple is nonbad by (3). Any nonzero character may be placed with alternating signs on the corresponding square to give a stress. These $w-1$ choices are disjoint across the five squares by their nonzero forward-rail position. Each adjacency event has probability $1/k^2$. Thus
$$
 \mathbb EP\ge1+5(w-1)/k^2-\Pr[\text{bad}]
 \ge1+4(w-1)/k^2.
$$

## Verification boundary

The standalone Lean file `PencilProof.lean` proves (1) itself, after clearing denominators, as `LiteralPencil.comparison`. The statement requires exactly the three finite abelian groups, the additive maps $B_s$ satisfying (SD), the arbitrary offset $g$, and the displayed definition of $A$. It directly uses the subtype of ordered pairs of five-tuples satisfying all fifteen memberships. The argument does not impose any size, characteristic or slope-linearity hypothesis on $U$ beyond the explicit hypotheses. The finite-field and residue-ring examples are paper illustrations only. Nothing is asserted for general rank-deficient differences or arbitrary indicators.

