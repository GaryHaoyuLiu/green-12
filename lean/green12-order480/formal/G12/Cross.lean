import G12.Small
import G12.ColumnSplit
import G12.Deficit
open Matrix Unitary
open scoped ComplexOrder ComplexConjugate Matrix

noncomputable section
namespace G12.Cross
open Finset G12.Finite G12.Deficit
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma a_bound (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    6^6 * (∑ i, firstDiag f i ^ 5) ≤ 5^5 * X (u f) := by
  rw [X, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i = 0
  · simp [hi, firstDiag, ft, hf, u]
  · have hp := firstDiag_nn f hn hf i
    unfold firstDiag at hp ⊢
    have hu := norm_nonneg (ft f i)
    have hv : 0 ≤ 1-‖ft f i‖ := by nlinarith
    simp only [u, if_neg hi]
    have h := Guards.firstBlock _ _ hu hv
    rw [add_sub_cancel] at h
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hu 4)]

lemma unit_norm (z : ℂ) : ‖G12.Finite.unit z‖ = 1 := by
  unfold G12.Finite.unit
  split
  · simp
  · rename_i hz
    simp [hz]

lemma cross_norm (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (h j k : Dual G) (hh : h = j+k) :
    Complex.normSq (gram f 0 h j k / 2) ≤ (‖ft f j‖ - ‖ft f k‖)^2 := by
  rw [finiteCross f hf h j k hh, Complex.normSq_eq_norm_sq, norm_div, norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let v := conj (G12.Finite.unit (ft f h)) * G12.Finite.unit (ft f j) * G12.Finite.unit (ft f k)
  have hv : ‖1+v‖ ≤ 2 := by
    simpa [v, norm_mul, unit_norm, one_add_one_eq_two] using norm_add_le (1 : ℂ) v
  rw [← sq_abs (‖ft f j‖ - ‖ft f k‖)]
  apply pow_le_pow_left₀ (by positivity)
  rw [show ‖(2:ℂ)‖ = 2 by norm_num, div_le_iff₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

variable [LinearOrder (Dual G)]

lemma cross_point (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (h : Dual G) (e : E (Dual G)) :
    Complex.normSq (blockB f h e) ≤ u f h * 
      (if h = e.1.1 + e.1.2 then u f e.1.1 * u f e.1.2 * (u f e.1.1-u f e.1.2)^2 else 0) := by
  rw [crossEntry f hn hf h e]
  rcases e with ⟨⟨j,k⟩,hjk⟩
  by_cases hh : h = j+k
  · by_cases hj : j = 0
    · simp [G12.Projection.d, hj, u]
    by_cases hk : k = 0
    · simp [G12.Projection.d, hk, u]
    have h0 := cross_norm f hf h j k hh
    by_cases hz : h = 0
    · have hjk' : j = -k := eq_neg_of_add_eq_zero_left (hh.symm.trans hz)
      rw [hjk', ftNeg, Complex.norm_conj] at h0
      have ht : Complex.normSq (gram f 0 h j k / 2) = 0 := by
        rw [hjk']
        exact le_antisymm (by simpa using h0) (Complex.normSq_nonneg _)
      simp only [Complex.normSq_mul, ht, mul_zero, show u f h = 0 by simp [u,hz], zero_mul, le_refl]
    simp only [G12.Projection.d,u, if_neg hj, if_neg hk, if_neg hz, if_pos hh,
      Complex.normSq_mul, Complex.normSq_ofReal, ← sq, 
      Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp only [← mul_assoc]
    apply mul_le_mul_of_nonneg_left h0
    positivity
  · have hs : (0 : Dual G)+h ≠ j+k := by simpa using hh
    simp [finiteOff f hf 0 h j k hs, hh]


section
variable {ι : Type} [Fintype ι] [AddCommGroup ι] [LinearOrder ι]
def crossTerm (U : ι → ℝ) (h j k : ι) : ℝ := 
  if h = j+k then U j * U k * (U j-U k)^2 else 0

lemma twice (U : ι → ℝ) (h : ι) :
    2*(∑ e : E ι, crossTerm U h e.val.1 e.val.2) =
     (∑ j, U j * U (h-j) * (U j-U (h-j))^2) := by
  have t (j k : ι) : crossTerm U h k j = crossTerm U h j k := by
    simp only [crossTerm, add_comm k j]
    split <;> ring
  have d (j : ι) : crossTerm U h j j = 0 := by simp [crossTerm]
  have h1 := sum_ordered (crossTerm U h)
  have g (j : ι) : (∑ k, crossTerm U h j k) = U j * U (h-j) * (U j-U (h-j))^2 := by
    have b (k : ι) : h=j+k ↔ k=h-j := by rw [eq_sub_iff_add_eq, add_comm k j, eq_comm (a:=h)]
    simp only [crossTerm, b, Fintype.sum_ite_eq']
  rw [show (∑ j, U j * U (h-j) * (U j-U (h-j))^2) = ∑ j, ∑ k, crossTerm U h j k by
        exact sum_congr rfl fun j _ => (g j).symm, h1]
  simp only [d, sum_const_zero, zero_add, mul_sum]
  exact sum_congr rfl fun e _ => by rw [t e.val.1 e.val.2, two_mul]

omit [LinearOrder ι] in
lemma row27 (U : ι → ℝ) (h : ι) (hU : ∀ i, 0 ≤ U i) :
    27*(∑ j, U j * U (h-j) * (U j-U (h-j))^2) ≤ 8*X U := by
  have s : (∑ j, U (h-j)^4) = X U := Fintype.sum_equiv (Equiv.subLeft h) 
    (fun j => U (h-j)^4) (fun i => U i^4) (fun _ => rfl)
  calc
    _ ≤ ∑ j, 4 * ((U j)^4 + (U (h-j))^4) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rcases le_total (U j) (U (h-j)) with h1|h1
      · linarith only [Seventh.rowUnordered _ _ (hU j) h1]
      · linarith only [Seventh.rowUnordered _ _ (hU (h-j)) h1]
    _ = _ := by rw [← mul_sum, sum_add_distrib, s]; unfold X; ring
end

lemma cross_rows (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (h : Dual G) :
    27*(crossDiag f h)^2 ≤ 4*u f h*X (u f) ∧
    4*(crossDiag f h)^2 ≤ u f h*(X (u f)-P (u f) h) := by
  have hU (i : Dual G) : 0 ≤ u f i := by unfold u; split <;> simp
  have he (i : Dual G) : u f (-i) = u f i := by simp [u, ftNeg]
  have hb : (crossDiag f h)^2 ≤ u f h*(∑ e : E (Dual G), crossTerm (u f) h e.val.1 e.val.2) := by
    rw [crossDiag_sq, mul_sum]
    refine sum_le_sum fun e _ => ?_
    unfold crossTerm
    split <;> rename_i h0 <;> simpa only [h0, if_true, if_false] using cross_point f hn hf h e
  have h1 := row27 (u f) h hU
  have h2 := crossDeficit (u f) he h
  rw [← twice] at h1 h2
  constructor
  · linarith only [hb, mul_le_mul_of_nonneg_left h1 (hU h)]
  · linarith only [hb, mul_le_mul_of_nonneg_left h2 (hU h)]
end G12.Cross
#print axioms G12.Cross.a_bound
#print axioms G12.Cross.cross_rows
