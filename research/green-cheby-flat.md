# A shifted cubic test for sparse regular hosts

A conditional result related to [Green, *Open Problems*, no. 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). There is no **fixed positive density floor** here. A near-flat spectral bound, together with a size condition, is essential to the statement. This is not a solution of the unrestricted problem.

## 1. Statement

Let $B$ be a zero-one matrix with $N$ rows and $N$ columns, $N\ge1$, every row and every column of sum $r>0$. With $J$ the all-ones matrix, assume
$$
 \|B-(r/N)J\|_{2\to2}\le K\sqrt r,\qquad
 K\ge1,\quad 20r\le N,\quad K^3N^2\le4r^3,\quad 1600K^5\le\sqrt r. \tag{1}
$$
The norm is the largest singular value. Equivalently, the squared Euclidean norm after left multiplication by any real row vector $z^\top$ is at most $K^2r\|z\|_2^2$. No assumption of edge transitivity, matrix symmetry, or a group action is needed. Set $D=N/r$, $W=DB$. Then
$$
 \mathbb E_{x_0,\ldots,x_4,y_0,\ldots,y_4}
 \prod_{i\bmod 5}\prod_{j=-1}^1 W(x_i,y_{i+j})\ \ge 1.             \tag{2}
$$
All means use independent uniform variables, with repetitions. In particular, take $B(x,a)=1_A(x+a)$ over any finite abelian group, where $|A|=r$. Relabeling the columns by a one-place shift gives $r^{15}\le N^5 L$ with precisely the fifteen required incidences $i,i+1,i+2$. For $K=1$, the lower size condition $r^3\ge N^2/4$ permits $r/N\longrightarrow0$; it is not an unconditional size threshold. The extra lower bound on $\sqrt r$ is not optimized.

## 2. A spectral inequality

For a real symmetric matrix $T$ with unit trial vector $v$, let $d=v^\top T v$. Fix $a,b\ge0$, $a/2\le d$. Assume for all unit $z$
$$
 0\le p(z)\le b,\qquad z^\top Tz\ge-a-p(z),\qquad
 \sum_j p(z_j)=P
$$
where the last equality holds for every orthonormal basis. Then
$$
 \operatorname{tr}T^5 \ge d^5
  +\tfrac34 a^2(\operatorname{tr}T^3-d^3)
  -\tfrac14 a^3(\operatorname{tr}T^2-d^2)
  -P(a+b)^2(3a/2+b)^2.                                            \tag{3}
$$
Indeed let $F(t)=(t+a)(t-a/2)^2t^2=t^5-3a^2t^3/4+a^3t^2/4$. It is increasing on $[a/2,\infty)$. There is an eigenvalue at least $d$. For each eigenvalue $\lambda_j$ with unit eigenvector $z_j$, $F(\lambda_j)\ge0$ unless $\lambda_j<-a$, and then
$$
 -F(\lambda_j)\le p(z_j)(a+b)^2(3a/2+b)^2.
$$
Sum in an eigenbasis, retaining at least $F(d)$ at the principal mode. This is **ChebyTrace.lean**. The cubic term reduces the coefficient of the second-trace loss to $1/4$; the exceptional directions are charged in aggregate, not by dimension times a worst-case shift.

## 3. Application to the rectangle transfer

Here $W$ can be any nonnegative square matrix of row and column **mean one**, $W\le D$. Put $M=W-J$ and suppose $\|M\|_{2\to2}\le Ns$ with $s\ge0$. Write
$$
 \pi_{xa}=W_{xa}/N^2,\quad v_{xa}=\sqrt{\pi_{xa}},\qquad
 T_{xa,yb}=\sqrt{\pi_{xa}\pi_{yb}}W_{xb}W_{ya}.
$$
The fifth trace expands to the left side of (2), and $d=v^\top Tv$ is the four-cycle density. For a real unit vector $z$ on pairs let $Z_{xa}=v_{xa}z_{xa}$ and write $R_x=\sum_a Z_{xa}$, $C_a=\sum_x Z_{xa}$. Put
$$ a_*=Ds^2,\qquad p(z)=Ns(\|R\|_2^2+\|C\|_2^2),\quad b_*=2s,\quad P=2Ns. $$
Cauchy gives $\|R\|_2^2,\|C\|_2^2\le1/N$ separately by the row and column hypotheses. Summing the squared norms over a complete orthonormal basis gives one for each, by orthogonality, proving the assertions about $p$ and $P$. Expanding,
$$
 z^\top Tz=(\sum_{x,a}Z_{xa})^2+2R^\top MC+\operatorname{tr}[(Z^\top M)^2].
$$
The middle term is at least $-p(z)$. The last term is at least $-\|Z^\top M\|_F^2\ge-N^2s^2\|Z\|_F^2\ge-Ds^2$; the first inequality follows by adding each entry to its transposed counterpart and squaring. Thus (3) applies with $a=a_*$ and $b=b_*$ provided $a_*/2\le d$.

We have $\operatorname{tr}T^2\le D^2d$ since $0\le W_{xb}W_{ya}\le D^2$. Set $h_{xa}=\mathbb E_{y,b}W_{ya}W_{xb}W_{yb}$. Then $(T^3)_{xa,xa}$ is $\pi_{xa}$ times the four-cycle density of $W$ under row and column probability laws $W_{ya}/N$ and $W_{xb}/N$. Two Cauchy inequalities give $(T^3)_{xa,xa}\ge\pi_{xa}h_{xa}^4$ and Jensen gives $\operatorname{tr}T^3\ge d^4$. Inserting both bounds in (3) proves **ChebyHost.lean**, including the weighted case. It does not follow that this lower bound is always at least one.

## 4. Scalar check for zero-one matrices

Suppose $W=DB$ as in §1. With $g(x,y)=N^{-1}\sum_a W_{xa}W_{ya}$ we have $\mathbb E g=1$, $\mathbb E g^2=d$, and $g(x,x)=D$. Consequently $N(d-1)\ge(D-1)^2$. A sufficient set of conditions is
$$
 D\ge20,\quad Ds\le2,\quad ND^3s^6\le16,\quad 1600N^2 s^5\le D^2. \tag{4}
$$
Indeed $a_*=Ds^2\le2s\le1/5$, so $a_*/2\le d$. The cubic contribution in (3) is nonnegative. The other two losses are at most
$$
 \frac{(Ds^2)^3 D^2d}{4} + 2Ns(4s)^2(5s)^2
 \le (4d+1/2)\frac{D^2}{N}\le5d(d-1).
$$
The last inequality uses $d\ge1$ and $5(D-1)^2\ge (9/2)D^2$. Finally $d^5-1-5d(d-1)=(d-1)^2(d^3+2d^2+3d-1)\ge0$. See **ChebyFlat.lean**.

Take $s=K/\sqrt r$. The centered norm assumption scales from raw $B$ to $W$, and (1) implies (4): $D^2s^2=K^2N^2/r^3\le4/K$, $ND^3s^6=(K^3N^2/r^3)^2$, and $1600N^2s^5/D^2=1600K^5/\sqrt r$. This proves the stated criterion. **ChebyDegree.lean** gives both the matrix statement (in trace notation) and the literal Green conclusion. The identification of the general matrix trace with (2) above is by direct expansion; the finite-abelian-group bridge is part of the formal proof.

## 5. Illustration on a family where the fourth trace is not close to one (paper example)

In projective three-space over a field of order $q$, take the incidence matrix of points and planes. Here $N=q^3+q^2+q+1$, $r=q^2+q+1$, each pair of distinct points has $q+1$ common planes, and dually for distinct planes. Thus $BB^\top=q^2 I+(q+1)J$. On the orthogonal complement of constants the centered norm is exactly $q<\sqrt r$. Since $r^3/N^2\to1$, (1) holds with $K=1$ for all sufficiently large $q$. In this example $d-1\sim q^{-1}$.

Nevertheless $\operatorname{tr}T^4\ge2-o(1)$ even after removing every transition sharing a row or column. The fourth trace is the cube count ($K_{4,4}$ minus a matching), with normalization $D^{12}/N^8\sim q^{-12}$. Four independent projective points, meaning that their vector representatives form a basis, have $(1+o(1))q^{12}$ ordered choices. Their four triples determine four distinct planes, yielding one assignment in the trace. Separately, choose a line and four distinct points on it and four distinct planes through it. There are $N(N-1)/[q(q+1)]\sim q^4$ lines; each line has $q+1$ points and is contained in $q+1$ planes. This gives another $(1+o(1))q^{12}$ assignments. The two sets are disjoint and all use distinct rows and distinct columns. This only obstructs a proposed fourth-trace trimming shortcut, not Green's inequality. The proof of (3) does not require closeness of the fourth trace.

