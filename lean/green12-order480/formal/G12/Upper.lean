import G12.BigTrace

namespace G12.Rect
open Matrix Finset
variable {n : Type*} [Fintype n] [DecidableEq n] (W : n → n → ℝ) (C : ℝ)
theorem square_upper_C (hw : ∀ a b, 0 ≤ W a b) (hub : ∀ a b, W a b ≤ C) (i : n × n) :
    (op W ^ 2) i i ≤ C^2*mass W i*deg W i := by
  rw [sq,Matrix.mul_apply]
  simp only [op,of_apply,deg,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hk : kern W i j ≤ C^2 := by
    change W i.1 j.2 * W j.1 i.2 ≤ C^2
    rw [sq]
    exact (mul_le_mul (hub i.1 j.2) (hub j.1 i.2) (hw _ _) (le_trans (hw _ _) (hub i.1 j.2)))
  rw [show kern W j i = kern W i j from mul_comm _ _]
  calc
    _ = (√(mass W i))^2 * (√(mass W j))^2 * (kern W i j)^2 := by ring
    _ ≤ _ := by
      rw [Real.sq_sqrt (mass_nonneg W hw _),Real.sq_sqrt (mass_nonneg W hw _)]
      nlinarith only [mul_le_mul_of_nonneg_left hk
        (mul_nonneg (mul_nonneg (mass_nonneg W hw i) (mass_nonneg W hw j)) (kern_nonneg W hw i j))]

theorem tr_upper_C (hw : ∀ a b, 0 ≤ W a b) (hub : ∀ a b, W a b ≤ C) :
    ((diagonal (deg W))^3*(op W)^2).trace ≤ C^2*mom W 4 := by
  simp only [Matrix.trace,diag_apply,Matrix.diagonal_pow,Matrix.diagonal_mul,Pi.pow_apply,mom,mul_sum]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [mul_le_mul_of_nonneg_left (square_upper_C W C hw hub i)
    (pow_nonneg (deg_nonneg W hw i) 3)]

variable [Nonempty n]
theorem tr_bound_C (hw : ∀ a b, 0 ≤ W a b) (hub : ∀ a b, W a b ≤ C)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ)) :
    25*(mom W 1)^5/27+20*(mom W 1)^2/9*(8*(mom W 1)*(mom W 2-(mom W 1)^2)/3 -
      (mom W 3-(mom W 1)^3)/2) + mom W 6/12 -C^2*mom W 4/108 ≤ (op W ^5).trace := by
  have hd : (diagonal (deg W)).IsHermitian := by simp [IsHermitian]
  have h := test_quad (op W) (diagonal (deg W)) (root W) (rooted W)
    (root_unit W hw row) (root_op W hw) (root_diag W) (S_psd W hw)
    _ _ _ (moments W hw).1 (moments W hw).2 (moment3 W hw)
  rw [trace_test _ _ (op_herm W) hd] at h
  linarith only [h, mixedTrace (op W) (deg W) (op_nonneg W hw),tr_lower W hw row col,tr_upper_C W C hw hub]

end G12.Rect
#print axioms G12.Rect.tr_bound_C
