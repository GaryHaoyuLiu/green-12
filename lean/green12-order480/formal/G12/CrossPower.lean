import G12.Deficit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace G12.Cross
open Finset G12.Deficit
variable {ι : Type} [Fintype ι]

theorem weightedFourth (r f g : ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ i, c * (r i)^4 ≤ (f i)^3 * g i) :
    c * (∑ i, r i)^4 ≤ (∑ i, f i)^3 * ∑ i, g i := by
  let m := fun i => (r i)^2 / f i
  have hm (i : ι) : 0 ≤ m i := div_nonneg (sq_nonneg _) (hf i)
  have hp (i : ι) : r i ^ 2 ≤ f i * m i := by
    rcases (hf i).eq_or_lt with e|p
    · have h₀ := h i
      rw [← e, zero_pow (by decide : 3 ≠ 0), zero_mul] at h₀
      have h' : r i = 0 := by
        by_contra hn
        exact (not_lt.mpr h₀) (mul_pos hc (show 0 < r i ^4 by positivity))
      simp [h', ← e]
    · exact (mul_div_cancel₀ _ p.ne').symm.le
  have hq (i : ι) : m i ^ 2 ≤ f i * (g i / c) := by
    rcases (hf i).eq_or_lt with e|p
    · simp [m, ← e]
    · unfold m
      field_simp
      convert h i using 1
      ring
  have H₁ := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => hf i) (fun i _ => hm i) (fun i _ => hp i)
  have H₂ := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => hf i) (fun i _ => div_nonneg (hg i) hc.le) (fun i _ => hq i)
  simp only [div_eq_mul_inv, ← sum_mul] at H₂
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hc] at H₂
  have H₃ := pow_le_pow_left₀ (sq_nonneg _) H₁ 2
  linarith only [mul_le_mul_of_nonneg_left H₃ hc.le,
    mul_le_mul_of_nonneg_left H₂ (sq_nonneg (∑ i, f i))]

variable [AddCommGroup ι]

theorem power_k (u d : ι → ℝ) (k : ℝ) (_hu : ∀ i, 0 ≤ u i)
    (hk : (∑ i, u i^2) ≤ k)
    (h1 : ∀ i, 27*d i^2 ≤ 4*u i*X u)
    (h2 : ∀ i, 4*d i^2 ≤ u i*(X u - P u i)) :
    4*27^9*(∑ i, d i^5)^4 ≤ 4^9*k^3*(X u)^9*deficit u := by
  let f := fun i => u i ^ 2
  let g := fun i => 4^9 * X u ^9 * (u i^4 * (X u - P u i))
  have hg (i : ι) : 0 ≤ g i := mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg (X_nonneg _) _))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (overlap_le u i)))
  have hh (i : ι) : 4*27^9*(d i^5)^4 ≤ f i ^ 3 * g i := by
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 27*d i^2 by positivity) (h1 i) 9
    have h₂ := h2 i
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁)
    unfold f g
    convert h₃ using 1 <;> ring
  have H := weightedFourth (fun i => d i ^ 5) f g (4*27^9) (by norm_num)
    (fun i => sq_nonneg _) hg hh
  have H' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (sum_nonneg fun i _ => sq_nonneg _) hk 3) (sum_nonneg (s:=univ) fun i _ => hg i)
  apply H.trans
  apply H'.trans
  unfold g deficit
  rw [← mul_sum]
  exact le_of_eq (by ring)

theorem power (u d : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (_hd : ∀ i, 0 ≤ d i)
    (h6 : (∑ i, u i^2) ≤ 6)
    (h1 : ∀ i, 27*d i^2 ≤ 4*u i*X u)
    (h2 : ∀ i, 4*d i^2 ≤ u i*(X u - P u i)) :
    4*27^9*(∑ i, d i^5)^4 ≤ 4^9*6^3*(X u)^9*deficit u :=
  power_k u d 6 hu h6 h1 h2

#print axioms weightedFourth
#print axioms power
end G12.Cross

