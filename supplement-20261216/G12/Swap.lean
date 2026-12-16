import G12.GramFinite
import G12.Spectral
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
noncomputable section
namespace G12.Finite
open Finset Matrix
open scoped BigOperators ComplexConjugate Classical ComplexOrder
variable {G : Type} [AddCommGroup G] [Fintype G]
abbrev Dual (G : Type) [AddCommGroup G] := AddChar G ℂ

theorem invFourier (f : G → ℝ) (x : G) :
    ∑ i : Dual G, ft f i * i x = (f x : ℂ) := by
  simp only [ft, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, sum_div, sum_mul]
  rw [sum_comm]
  have aux (i : Dual G) (z : G) :
      (f z : ℂ)*conj (i z)*i x = (f z : ℂ)*i (x-z) := by
    rw [i.map_sub_eq_div, ← i.inv_apply_eq_conj, div_eq_mul_inv]
    ring
  simp only [aux, ← Finset.sum_div, ← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
  simp

def weights (f : G → ℝ) (p : G × G) : ℝ :=
  Real.sqrt (f (p.1 + p.2)) / (Fintype.card G : ℝ)
def transfer (f : G → ℝ) : Matrix (G × G) (G × G) ℂ :=
  Matrix.of fun p q => (weights f p : ℂ) * (weights f q : ℂ) *
    (f (p.1+q.2) : ℂ) * (f (q.1+p.2) : ℂ)

def vcol (f : G → ℝ) (p : G × G) (i j : Dual G) : ℂ :=
  (weights f p : ℂ) * (Real.sqrt ‖ft f i‖ : ℂ) * (Real.sqrt ‖ft f j‖ : ℂ) *
  unit (ft f i) * i p.1 * conj (j p.2)

def negBlock (f : G → ℝ) : Matrix (G × G) (Dual G × Dual G) ℂ :=
  Matrix.of fun p e => (vcol f p e.1 e.2 - vcol f p e.2 e.1) / 2
def posBlock (f : G → ℝ) : Matrix (G × G) (Dual G × Dual G) ℂ :=
  Matrix.of fun p e => (vcol f p e.1 e.2 + vcol f p e.2 e.1) / 2

lemma columnProd (f : G → ℝ) (p q : G × G) (i j : Dual G) :
    vcol f p i j * conj (vcol f q j i) =
    (weights f p : ℂ) * (weights f q : ℂ) *
      (ft f i * i (p.1+q.2)) * conj (ft f j * j (q.1+p.2)) := by
  have sq (z : ℂ) : (Real.sqrt ‖z‖ : ℂ)^2 * unit z = z := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), unit_times]
  conv_rhs =>
    rw [← sq (ft f i), ← sq (ft f j)]
  simp only [vcol, map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply,
    AddChar.map_add_eq_mul]
  ring

theorem kernelSwap (f : G → ℝ) (p q : G × G) :
    ∑ i : Dual G, ∑ j : Dual G, vcol f p i j * conj (vcol f q j i)
    = transfer f p q := by
  simp_rw [columnProd]
  simp only [← mul_sum, ← sum_mul, ← map_sum, invFourier, Complex.conj_ofReal]
  rfl

lemma sym_diff_identity (a b c d : ℂ) :
    (a+b)/2 * conj ((c+d)/2) - (a-b)/2 * conj ((c-d)/2) =
    (a*conj d + b*conj c)/2 := by
  simp [map_add, map_sub, map_div₀, map_ofNat]
  ring

theorem matrixSwap (f : G → ℝ) :
    transfer f + negBlock f * (negBlock f)ᴴ = posBlock f * (posBlock f)ᴴ := by
  rw [← eq_sub_iff_add_eq]
  ext p q
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib,
    Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, posBlock, negBlock,
    Matrix.of_apply, sym_diff_identity, ← sum_div, sum_add_distrib]
  rw [kernelSwap, sum_comm (f := fun (i j : Dual G) =>
    vcol f p j i * conj (vcol f q i j)), kernelSwap]
  ring

theorem majorant (f : G → ℝ) :
    (transfer f + negBlock f * (negBlock f)ᴴ).PosSemidef := by
  rw [matrixSwap]
  exact Matrix.posSemidef_self_mul_conjTranspose _


def wvec (f : G → ℝ) (p : G × G) : ℂ := weights f p

lemma weightedMean (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (g : G × G → ℂ) :
    (∑ p, (wvec f p)^2 * g p) =
    𝔼 z, 𝔼 a, (f z : ℂ) * g (a, z-a) := by
  let swap : G × G ≃ G × G :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  simp only [Fintype.expect_eq_sum_div_card, sum_div]
  rw [← Fintype.sum_prod_type (fun p : G × G => ((f p.1 : ℂ) *
       g (p.2, p.1-p.2)) / Fintype.card G / Fintype.card G)]
  apply Fintype.sum_equiv swap
  intro p
  simp [swap, wvec, weights, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (hn _)]
  ring

theorem wvecUnit (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    star (wvec f) ⬝ᵥ wvec f = 1 := by
  have aux := weightedMean f hn (fun _ => 1)
  simpa [dotProduct, wvec, Complex.star_def, pow_two, hf] using aux

theorem hermitian (f : G → ℝ) : (transfer f).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro p q
  simp only [transfer, of_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
  ring

def amp (f : G → ℝ) (i j : Dual G) : ℂ :=
    (Real.sqrt ‖ft f i‖ : ℂ) * (Real.sqrt ‖ft f j‖ : ℂ)

lemma vcolCoords (f : G → ℝ) (a z : G) (i j : Dual G) :
    vcol f (a, z-a) i j = wvec f (a,z-a) * amp f i j *
      (unit (ft f i) * ((i+j) a * conj (j z))) := by
  simp only [vcol, amp, wvec, AddChar.map_sub_eq_div, div_eq_mul_inv, j.inv_apply_eq_conj,
    map_mul, starRingEnd_self_apply, AddChar.add_apply]
  ring

lemma negCoords (f : G → ℝ) (a z : G) (i j : Dual G) :
    negBlock f (a,z-a) (i,j) = wvec f (a,z-a) * amp f i j * q f i j a z / 2 := by
  simp only [negBlock, of_apply, vcolCoords, q, amp]
  ring

theorem matrixGram (f : G → ℝ) (hn : ∀ z, 0 ≤ f z)
    (i j k l : Dual G) :
    ((negBlock f)ᴴ * negBlock f) (i,j) (k,l) =
      (amp f i j * amp f k l / 4) * gram f i j k l := by
  let g : G × G → ℂ := fun p =>
    conj (q f i j p.1 (p.1+p.2)) * q f k l p.1 (p.1+p.2)
  have aux : (∑ p, (wvec f p)^2 * g p) = gram f i j k l := by
    rw [weightedMean f hn]
    simp [g, gram, mul_comm]
  rw [← aux, mul_sum, Matrix.mul_apply]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  have c (h k : Dual G) : negBlock f (a,b) (h,k) =
      wvec f (a,b) * amp f h k * q f h k a (a+b) / 2 := by
    simpa using negCoords f a (a+b) h k
  simp only [conjTranspose_apply, Complex.star_def, c, map_div₀, map_mul, map_ofNat,
     g, wvec, amp, Complex.conj_ofReal]
  ring


lemma ftNeg (f : G → ℝ) (i : Dual G) :
    ft f (-i) = conj (ft f i) := by
  simp [ft, Fintype.expect_eq_sum_div_card, map_sum,
    AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

lemma weightedColumn (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (i j : Dual G) :
    (∑ p, wvec f p * vcol f p i j) =
      if j = -i then (‖ft f i‖ : ℂ)^2 else 0 := by
  let g : G × G → ℂ := fun p =>
    amp f i j * (unit (ft f i) * ((i+j) p.1 * conj (j (p.1+p.2))))
  have aux : (∑ p, wvec f p * vcol f p i j) = ∑ p, (wvec f p)^2 * g p := by
    apply sum_congr rfl
    rintro ⟨a,b⟩ _
    have c : vcol f (a,b) i j = wvec f (a,b) * amp f i j *
        (unit (ft f i) * ((i+j) a * conj (j (a+b)))) := by
      simpa using vcolCoords f a (a+b) i j
    rw [c]; dsimp [g]; ring
  rw [aux, weightedMean f hn]
  simp only [g, add_sub_cancel, ← mul_expect, ← expect_mul,
    AddChar.expect_eq_ite]
  by_cases hh : j = -i
  · subst j
    have hh' : ((Real.sqrt ‖ft f i‖ : ℂ) * (Real.sqrt ‖ft f i‖ : ℂ)) = ‖ft f i‖ := by
      rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
    simp only [add_neg_cancel, if_true, one_mul, amp, ftNeg, RCLike.norm_conj, hh']
    have hh1 : ft f i * ft f (-i) = (‖ft f i‖ : ℂ)^2 := by
      rw [ftNeg, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [← hh1]
    conv_rhs => rhs; unfold ft
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro z _
    rw [← mul_assoc (‖ft f i‖ : ℂ) (unit (ft f i)), unit_times]
    ring
  · have hh' : i+j ≠ 0 := fun e => hh (eq_neg_of_add_eq_zero_right e)
    simp [hh, hh']


lemma contract {X Y : Type} [Fintype X] [Fintype Y]
    (a b : X → Y → ℂ) :
    (∑ x, ∑ x', ∑ y, a x y * b x' y) =
    ∑ y, (∑ x, a x y) * (∑ x', b x' y) := by
  have t (x : X) : (∑ x', ∑ y, a x y * b x' y) =
      ∑ y, a x y * ∑ x', b x' y := by rw [sum_comm]; simp only [mul_sum]
  simp_rw [t]
  rw [sum_comm]
  simp only [sum_mul]

theorem rayleigh (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) :
    star (wvec f) ⬝ᵥ ((transfer f) *ᵥ (wvec f)) =
      ∑ i : Dual G, (‖ft f i‖ : ℂ)^4 := by
  let a := fun (p : G × G) (e : Dual G × Dual G) => wvec f p * vcol f p e.1 e.2
  let b := fun (p : G × G) (e : Dual G × Dual G) => conj (wvec f p * vcol f p e.2 e.1)
  have hz : star (wvec f) ⬝ᵥ ((transfer f) *ᵥ (wvec f)) =
      ∑ p, ∑ q, ∑ e, a p e * b q e := by
    simp only [mulVec, dotProduct, Pi.star_apply,
      a, b, ← kernelSwap, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [wvec, Complex.star_def, map_mul, Complex.conj_ofReal]
    ring
  rw [hz, contract, Fintype.sum_prod_type]
  simp only [a, b, ← map_sum, weightedColumn f hn]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (-i)]
  · simp [ftNeg]
    ring
  · intro j _ hj
    simp [hj]
  · simp

#print axioms wvecUnit
#print axioms hermitian
#print axioms matrixGram
#print axioms rayleigh

theorem transfer_bound (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    (∑ i : Dual G, ‖ft f i‖^4)^5 ≤
    ((transfer f)^5).trace.re + (((negBlock f)ᴴ * negBlock f)^5).trace.re := by
  apply G12.Spectral.gram_majorant (hermitian f) (negBlock f) (majorant f)
    (wvec f) (wvecUnit f hn hf)
  rw [rayleigh f hn]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, le_refl]

#print axioms transfer_bound

#print axioms invFourier
#print axioms majorant
end G12.Finite

