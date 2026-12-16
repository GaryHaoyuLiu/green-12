import G12.Cyclic
import G12.Close
noncomputable section
namespace G12
open Finset G12.Finite
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Green problem 12 for subsets of density at least one seventh. -/
theorem green12_one_seventh (A : Finset G) (hA : Fintype.card G ≤ 7 * A.card) :
    A.card^15 ≤ Fintype.card G ^ 5 *
      (univ.filter fun p : (Fin 5 → G) × (Fin 5 → G) =>
        ∀ i : Fin 5, p.1 i + p.2 i ∈ A ∧ p.1 i + p.2 (i+1) ∈ A ∧ p.1 i + p.2 (i+2) ∈ A).card := by
  have hN := Fintype.card_pos (α := G)
  have ha : 0 < A.card := by omega
  change A.card^15 ≤ Fintype.card G ^ 5 * cyclicCount A
  rw [cyclic_eq, count_iff A (card_pos.mp ha)]
  apply seventh _ (densNN A) (densMean A (card_pos.mp ha))
  intro z
  unfold G12.Finite.dens
  split
  · rw [div_le_iff₀ (Nat.cast_pos.mpr ha)]
    exact_mod_cast hA
  · norm_num
end G12
#check G12.green12_one_seventh
#print axioms G12.green12_one_seventh
