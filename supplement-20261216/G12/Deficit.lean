import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Weighted overlap identities for the density bounds. No order or nonzero
frequency hypotheses on the finite abelian group; multiplicities retained. -/
namespace G12.Deficit
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [AddCommGroup ι]

def X (u : ι → ℝ) := ∑ i, u i ^ 4
def P (u : ι → ℝ) (h : ι) := ∑ i, u i ^ 2 * u (i-h) ^ 2
def deficit (u : ι → ℝ) := ∑ i, u i ^ 4 * (X u - P u i)

lemma overlap_nonneg (u : ι → ℝ) (h : ι) : 0 ≤ P u h :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

omit [AddCommGroup ι] in
lemma X_nonneg (u : ι → ℝ) : 0 ≤ X u :=
  sum_nonneg fun i _ => by positivity

theorem variance (u : ι → ℝ) (h : ι) :
    ∑ i, (u i ^ 2 - u (i-h) ^ 2) ^ 2 = 2 * (X u - P u h) := by
  have hh : (∑ i, u (i-h)^4) = X u := by
    exact Equiv.sum_comp (Equiv.subRight h) (fun i => u i ^ 4)
  calc
    _ = ∑ i, (u i ^ 4 + u (i-h)^4 - 2 * (u i ^ 2 * u (i-h) ^ 2)) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hh]
      unfold X P
      ring

lemma overlap_le (u : ι → ℝ) (h : ι) : P u h ≤ X u := by
  have h₀ : 0 ≤ ∑ i, (u i ^ 2 - u (i-h) ^ 2)^2 :=
    sum_nonneg fun i _ => sq_nonneg _
  rw [variance] at h₀
  linarith

lemma deficit_range (u : ι → ℝ) : 0 ≤ deficit u ∧ deficit u ≤ (X u)^2 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (sub_nonneg.mpr (overlap_le u i))
  · calc
      _ ≤ ∑ i, u i ^ 4 * X u := by
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (sub_le_self _ (overlap_nonneg u i)) (by positivity)
      _ = _ := by rw [← sum_mul, sq]; rfl

lemma deficit_expand (u : ι → ℝ) :
    ∑ i, u i ^ 4 * P u i = (X u)^2 - deficit u := by
  unfold deficit
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, sq]
  unfold X
  ring

lemma pointMoment (u : ι → ℝ) (d : ι) :
    (∑ i, u i ^ 4 * u (i-d)) ^ 2 ≤ X u * ∑ i, u i ^ 4 * u (i-d)^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => u i ^ 2)
    (fun i => u i ^ 2 * u (i-d))
  simp_rw [← mul_assoc, ← pow_add, mul_pow, ← pow_mul] at hc
  exact hc

theorem mainMoment (u : ι → ℝ) (he : ∀ i, u (-i) = u i) :
    ∑ d, u d ^ 2 * (∑ i, u i ^ 4 * u (i-d)) ^ 2 ≤ (X u)^3 - X u * deficit u := by
  calc
    _ ≤ ∑ d, u d ^ 2 * (X u * ∑ i, u i ^ 4 * u (i-d)^2) := by
      exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (pointMoment u d) (sq_nonneg _)
    _ = X u * ∑ i, u i ^ 4 * P u i := by
      unfold P
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro d _
      have eh : u (d-i) = u (i-d) := by rw [← neg_sub, he]
      rw [eh]
      ring
    _ = _ := by rw [deficit_expand]; ring

theorem orderedMoment (u : ι → ℝ) (he : ∀ i, u (-i) = u i) :
    ∑ i, ∑ j, ∑ k, u i^4 * u j^4 * u k * u (i+j-k) * u (i-k)^2 ≤
      (X u)^3 - X u * deficit u := by
  apply le_trans _ (mainMoment u he)
  have ep : ∀ d, (∑ j, u j ^ 4 * u (j+d)) = (∑ j, u j ^ 4 * u (j-d)) := by
    intro d
    refine Fintype.sum_equiv (Equiv.neg ι) _ _ ?_
    intro j
    change _ = u (-j) ^ 4 * u (-j-d)
    rw [he, sub_eq_add_neg, ← neg_add, he]
  have rev : ∀ i j, (∑ k, u i^4 * u j^4 * u k * u (i+j-k) * u (i-k)^2) =
      ∑ d, u d^2 * (u i^4 * u (i-d)) * (u j^4 * u (j+d)) := by
    intro i j
    refine Fintype.sum_equiv (Equiv.subLeft i) _ _ ?_
    intro k
    change _ = u (i-k)^2 * (u i^4 * u (i-(i-k))) * (u j^4 * u (j+(i-k)))
    rw [sub_sub_cancel, ← add_sub_assoc, add_comm j i]
    ring
  apply le_of_eq
  simp_rw [rev]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp_rw [← mul_sum, ep]
  rw [← sum_mul, ← mul_sum, mul_assoc, ← sq]

theorem crossDeficit (u : ι → ℝ) (he : ∀ i, u (-i) = u i) (h : ι) :
    4 * ∑ j, u j * u (h-j) * (u j-u (h-j))^2 ≤ 2 * (X u - P u h) := by
  rw [← variance, mul_sum]
  apply sum_le_sum
  intro j _
  have eh : u (h-j) = u (j-h) := by rw [← neg_sub, he]
  rw [eh]
  nlinarith only [sq_nonneg ((u j - u (j-h)) ^ 2)]

#print axioms crossDeficit
#print axioms mainMoment
#print axioms orderedMoment
end
end G12.Deficit
