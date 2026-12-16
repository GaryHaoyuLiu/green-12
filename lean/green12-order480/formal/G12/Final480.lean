import G12.Final
import G12.Local480

namespace G12
open Finset
open scoped Classical

/-- Green #12 on every finite abelian group of order at most 480, all subsets
including the empty set. The ten coordinates may repeat. -/
theorem green12_order_480 {G : Type} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hsize : Fintype.card G ≤ 480) :
    A.card^15 ≤ Fintype.card G ^ 5 *
      (univ.filter fun p : (Fin 5 → G) × (Fin 5 → G) =>
        ∀ i : Fin 5, p.1 i + p.2 i ∈ A ∧ p.1 i + p.2 (i+1) ∈ A ∧ p.1 i + p.2 (i+2) ∈ A).card := by
  rcases le_total (Fintype.card G) (7 * A.card) with h|h
  · exact green12_one_seventh A h
  · change A.card^15 ≤ Fintype.card G ^ 5 * cyclicCount A
    rw [cyclic_eq]
    exact G12.Finite.count480 A hsize h

end G12
#check G12.green12_order_480
#print axioms G12.green12_order_480
