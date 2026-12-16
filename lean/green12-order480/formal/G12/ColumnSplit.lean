import G12.Pairs
import G12.Block

noncomputable section
namespace G12.Finite
open Finset Matrix
open scoped BigOperators ComplexConjugate Classical ComplexOrder

section
variable {ι : Type} [Fintype ι] [LinearOrder ι] [Zero ι]

def cut (i j : ι) : ℂ := if i=0 ∨ j=0 then 0 else 1

lemma split_sum (g : ι → ι → ℂ) (symm : ∀ i j, g i j = g j i) (diag : ∀ i, g i i = 0) :
    (∑ i, ∑ j, g i j) = (∑ j, 2 * g 0 j) +
      ∑ e : E ι, 2 * cut e.val.1 e.val.2 * g e.val.1 e.val.2 := by
  let h := fun i j => cut i j * g i j
  have eq (i j : ι) : g i j =
      (if i=0 then g 0 j else 0) + (if j=0 then g 0 i else 0) + h i j := by
    by_cases hi : i=0
    · subst i
      by_cases hj : j=0 <;> simp [hj,h,cut,diag]
    · by_cases hj : j=0
      · simp [hj,hi,h,cut,symm i 0]
      · simp [hj,hi,h,cut]
  have hh (i j : ι) : h i j + h j i = 2 * cut i j * g i j := by
    have c : cut j i = cut i j := by simp [cut, or_comm]
    simp only [h,c,symm j i]
    ring
  calc
    _ = ∑ i, ∑ j, ((if i=0 then g 0 j else 0) + (if j=0 then g 0 i else 0) + h i j) := by
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => eq i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ordered h, hh]
      simp [h,diag,Finset.sum_ite_irrel, sum_add_distrib, two_mul,cut]
end

variable {G : Type} [AddCommGroup G] [Fintype G]

def firstCol (f : G → ℝ) : Matrix (G × G) (Dual G) ℂ :=
  Matrix.of fun p h => (Real.sqrt 2 : ℂ) * negBlock f p (0,h)

variable [LinearOrder (Dual G)]

def secondCol (f : G → ℝ) : Matrix (G × G) (E (Dual G)) ℂ :=
  Matrix.of fun p e => (Real.sqrt 2 : ℂ) * cut e.val.1 e.val.2 * negBlock f p e.val

def twoCol (f : G → ℝ) : Matrix (G × G) (Dual G ⊕ E (Dual G)) ℂ :=
  Matrix.of fun p => Sum.elim (firstCol f p) (secondCol f p)

lemma sqrt2_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  simp

omit [Fintype G] in
lemma congr_cut (i j : Dual G) :
    (Real.sqrt 2 : ℂ) * cut i j * conj ((Real.sqrt 2 : ℂ) * cut i j) = 2 * cut i j := by
  unfold cut
  split <;> simp [← sq, sqrt2_sq]

lemma twoCol_prod (f : G → ℝ) :
    twoCol f * (twoCol f)ᴴ = negBlock f * (negBlock f)ᴴ := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  let g := fun i j : Dual G => negBlock f p (i,j) * conj (negBlock f q (i,j))
  have gs (i j : Dual G) : g i j = g j i := by
    simp only [g, negBlock, Matrix.of_apply, map_div₀, map_sub, map_ofNat]
    ring
  have gd (i : Dual G) : g i i = 0 := by simp [g,negBlock]
  simp only [Matrix.conjTranspose_apply,Complex.star_def]
  rw [split_sum g gs gd]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp only [twoCol, of_apply, Sum.elim_inl, firstCol, map_mul, Complex.conj_ofReal, g]
    linear_combination (negBlock f p (0,i)*conj (negBlock f q (0,i))) * sqrt2_sq
  · apply sum_congr rfl
    intro e _
    simp only [twoCol, of_apply, Sum.elim_inr, secondCol,g]
    rw [← congr_cut e.val.1 e.val.2, map_mul _ _ (negBlock f q e.val)]
    ring

abbrev blockA (f : G → ℝ) := (firstCol f)ᴴ * firstCol f
abbrev blockB (f : G → ℝ) := (firstCol f)ᴴ * secondCol f
abbrev blockQ (f : G → ℝ) := (secondCol f)ᴴ * secondCol f

lemma twoCol_gram (f : G → ℝ) :
    (twoCol f)ᴴ * twoCol f = Matrix.fromBlocks (blockA f) (blockB f) (blockB f)ᴴ (blockQ f) := by
  simp only [blockB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  ext (i|i) (j|j) <;> rfl

theorem block_bound (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    (∑ i : Dual G, ‖ft f i‖^4)^5 ≤ ((transfer f)^5).trace.re +
      ((Matrix.fromBlocks (blockA f) (blockB f) (blockB f)ᴴ (blockQ f))^5).trace.re := by
  rw [← twoCol_gram, ← G12.Spectral.swap_trace_pow (twoCol f) ((twoCol f)ᴴ) 4, twoCol_prod,
    G12.Spectral.swap_trace_pow (negBlock f) ((negBlock f)ᴴ) 4]
  exact transfer_bound f hn hf

lemma scaled_gram {P I J K : Type} [Fintype P]
    (U : Matrix P I ℂ) (V : Matrix P J ℂ)
    (X : Matrix P K ℂ) (Y : Matrix P K ℂ)
    (i : I) (j : J) (k l : K) (a b : ℂ)
    (hx : ∀ p, U p i = a * X p k)
    (hy : ∀ p, V p j = b * Y p l) :
    (Uᴴ * V) i j = conj a * b * (Xᴴ * Y) k l := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, hx,hy, map_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [LinearOrder (Dual G)] in
lemma firstEntry (f : G → ℝ) (hn : ∀ z, 0 ≤ f z)
    (i j : Dual G) :
    blockA f i j = (amp f 0 i * amp f 0 j / 2) * gram f 0 i 0 j := by
  rw [blockA, scaled_gram _ _ (negBlock f) (negBlock f) i j (0,i) (0,j)
    (Real.sqrt 2) (Real.sqrt 2) (by intro; rfl) (by intro; rfl),
    Complex.conj_ofReal, ← sq, sqrt2_sq, matrixGram f hn]
  ring

lemma cut_amp (f : G → ℝ) (i j : Dual G) :
    cut i j * amp f i j = (Real.sqrt (u f i * u f j) : ℂ) := by
  by_cases hi : i=0
  · simp [cut,u,hi]
  by_cases hj : j=0
  · simp [cut,u,hj]
  simp [u,hi,hj,cut,amp,Real.sqrt_mul (norm_nonneg _)]

lemma secondEntry (f : G → ℝ) (hn : ∀ z, 0 ≤ f z)
    (e e' : E (Dual G)) :
    blockQ f e e' =
      (Real.sqrt (G12.Projection.d (u f) e) : ℂ) *
      (Real.sqrt (G12.Projection.d (u f) e') : ℂ) *
      (gram f e.1.1 e.1.2 e'.1.1 e'.1.2 / 2) := by
  rw [blockQ, scaled_gram _ _ (negBlock f) (negBlock f) e e' e.val e'.val
    ((Real.sqrt 2 : ℂ) * cut e.val.1 e.val.2) ((Real.sqrt 2 : ℂ) * cut e'.val.1 e'.val.2)
    (by intro; rfl) (by intro; rfl)]
  rcases e with ⟨⟨i,j⟩,hij⟩
  rcases e' with ⟨⟨k,l⟩,hkl⟩
  simp only [G12.Projection.d, ← cut_amp, matrixGram f hn, map_mul, Complex.conj_ofReal]
  have hc : conj (cut i j) = cut i j := by unfold cut; split <;> simp
  rw [hc]
  linear_combination (cut i j * cut k l * amp f i j * amp f k l * gram f i j k l / 4) * sqrt2_sq

lemma crossEntry (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (h : Dual G) (e : E (Dual G)) :
    blockB f h e =
      (Real.sqrt ‖ft f h‖ : ℂ) * (Real.sqrt (G12.Projection.d (u f) e) : ℂ) *
      (gram f 0 h e.1.1 e.1.2 / 2) := by
  rw [blockB, scaled_gram _ _ (negBlock f) (negBlock f) h e (0,h) e.val
    (Real.sqrt 2) ((Real.sqrt 2 : ℂ) * cut e.val.1 e.val.2) (by intro; rfl) (by intro; rfl)]
  rcases e with ⟨⟨i,j⟩,hij⟩
  have amp0 : amp f 0 h = (Real.sqrt ‖ft f h‖ : ℂ) := by simp [amp, ft, hf]
  simp only [G12.Projection.d, ← cut_amp, matrixGram f hn, Complex.conj_ofReal, amp0]
  linear_combination (cut i j * (Real.sqrt ‖ft f h‖ : ℂ) * amp f i j * gram f 0 h i j / 4) * sqrt2_sq

def firstDiag (f : G → ℝ) (i : Dual G) := ‖ft f i‖ * (1-‖ft f i‖)
def crossDiag (f : G → ℝ) (i : Dual G) :=
  Real.sqrt (∑ e, Complex.normSq (blockB f i e))

omit [LinearOrder (Dual G)] in
lemma blockA_diag (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    blockA f = G12.Block.rd (firstDiag f) := by
  ext i j
  rw [firstEntry f hn, G12.Block.rd]
  by_cases hij : i = j
  · subst j
    have amp0 : amp f 0 i = (Real.sqrt ‖ft f i‖ : ℂ) := by simp [amp, ft, hf]
    rw [diagonal_apply_eq, finiteFirst f hf, amp0, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (norm_nonneg _)]
    simp [firstDiag]
    ring
  · rw [diagonal_apply_ne _ hij, finiteOff f hf _ _ _ _ (by simpa using hij)]
    ring

lemma crossDiag_sq (f : G → ℝ) (i : Dual G) :
    (crossDiag f i)^2 = ∑ e, Complex.normSq (blockB f i e) :=
  Real.sq_sqrt (sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

lemma blockB_diag (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    blockB f * (blockB f)ᴴ = G12.Block.rd (fun i => (crossDiag f i)^2) := by
  ext i j
  rw [G12.Block.rd]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, G12.Block.rows, crossDiag_sq]
  · rw [diagonal_apply_ne _ hij, Matrix.mul_apply]
    apply sum_eq_zero
    intro e _
    rw [conjTranspose_apply, Complex.star_def, crossEntry f hn hf, crossEntry f hn hf]
    by_cases h : (0:Dual G) + i = e.val.1 + e.val.2
    · have h' : (0:Dual G) + j ≠ e.val.1 + e.val.2 := by
        rw [← h]
        simpa using Ne.symm hij
      rw [finiteOff f hf 0 j _ _ h']
      simp
    · rw [finiteOff f hf 0 i _ _ h]
      simp

omit [LinearOrder (Dual G)] in
lemma firstDiag_nn (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (i : Dual G) : 0 ≤ firstDiag f i := by
  have hp : (blockA f).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  rw [blockA_diag f hn hf, G12.Block.rd, Matrix.posSemidef_diagonal_iff] at hp
  exact (Complex.nonneg_iff.mp (hp i)).1

theorem block_certificate (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hua : (∑ i, firstDiag f i ^ 5) ≤ a ^ 5) (hdb : (∑ i, crossDiag f i ^ 5) ≤ b ^ 5)
    (hqc : ((blockQ f)^5).trace.re ≤ c ^ 5)
    (hbud : a^5+c^5+5*b^2*(a+c)*(a^2+c^2+b^2) ≤ (∑ i : Dual G, ‖ft f i‖^4)^5 - 1) :
    1 ≤ ((transfer f)^5).trace.re := by
  have hx := block_bound f hn hf
  rw [blockA_diag f hn hf] at hx
  have hy := G12.Block.restrict (firstDiag f) (crossDiag f) (blockQ f) (blockB f)
    (blockB_diag f hn hf) (Matrix.posSemidef_conjTranspose_mul_self _)
    (firstDiag_nn f hn hf) (fun _ => Real.sqrt_nonneg _) a b c ha hb hc hua hdb hqc
  linarith only [hx, hy, hbud]

#print axioms block_certificate
#print axioms blockB_diag
#print axioms secondEntry
end G12.Finite
