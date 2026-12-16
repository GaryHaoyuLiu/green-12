import G12.CornerMoment
import G12.Cyclic
import G12.Bridge

noncomputable section
namespace G12.Finite
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- A Hellinger-affinity sufficient condition, directly for Green's original count. -/
theorem corner_sufficient (A : Finset G) (ha : 1 ≤ Rect.affinity (host (dens A))) :
    A.card^15 ≤ (Fintype.card G)^5 * cyclicCount A := by
  by_cases he : A.Nonempty
  · rw [cyclic_eq, count_iff A he, host_trace _ (densNN A)]
    have hl := Rect.affinity_bound _ (show ∀ i j, 0 ≤ host (dens A) i j from fun _ _ => densNN A _)
      (Rect.totalMass _ (host_row _ (densMean A he)))
    have hh := pow_le_pow_left₀ zero_le_one ha 4
    rw [one_pow] at hh
    exact hh.trans hl
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

/-- Direct finite version of the fourth/fifth trace inequality. -/
theorem corner_count (A : Finset G) (he : A.Nonempty) :
    let W := host (dens A)
    (A.card:ℝ)^15 * (Rect.mom W 2)^6 ≤
      (Fintype.card G:ℝ)^5 * cyclicCount A * ((Rect.op W ^4).trace)^2 := by
  let W := host (dens A)
  have h := Rect.fourth_fifth W (fun _ _ => densNN A _)
    (Rect.totalMass _ (host_row _ (densMean A he)))
  have hh : (A.card:ℝ)^15 * (Rect.op W ^5).trace =
      (Fintype.card G:ℝ)^5 * cyclicCount A := by
    dsimp only [W]
    rw [←host_trace _ (densNN A),cyclic_eq,trace_count, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast A.card, ← Complex.ofReal_natCast (labelledCount A),
      ← Complex.ofReal_pow,← Complex.ofReal_div,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    have hm : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
    field_simp
  change (A.card:ℝ)^15 * (Rect.mom W 2)^6 ≤ _
  rw [← hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

#print axioms corner_sufficient
#print axioms corner_count
end G12.Finite

