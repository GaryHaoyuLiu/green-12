import G12.Final
open Finset
open scoped Classical
noncomputable section
theorem externalGreenSeventh {G : Type} [Fintype G] [AddCommGroup G]
    (A : Finset G) (h : Fintype.card G ≤ 7 * A.card) :
    A.card^15 ≤ Fintype.card G^5 *
      (univ.filter fun p : (Fin 5 → G) × (Fin 5 → G) =>
        ∀ (i d : Fin 5), d.val < 3 → p.1 i + p.2 (i+d) ∈ A).card := by
  have H : (univ.filter fun p : (Fin 5 → G) × (Fin 5 → G) =>
        ∀ (i d : Fin 5), d.val < 3 → p.1 i + p.2 (i+d) ∈ A) =
      (univ.filter fun p : (Fin 5 → G) × (Fin 5 → G) =>
        ∀ i : Fin 5, p.1 i + p.2 i ∈ A ∧ p.1 i + p.2 (i+1) ∈ A ∧ p.1 i + p.2 (i+2) ∈ A) := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h₁ i
      exact ⟨by simpa using h₁ i 0 (by decide), h₁ i 1 (by decide), h₁ i 2 (by decide)⟩
    · intro h₁ i d hd
      have hh : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases hh with rfl | rfl | rfl
      · simpa using (h₁ i).1
      · exact (h₁ i).2.1
      · exact (h₁ i).2.2
  rw [H]
  exact G12.green12_one_seventh A h
#print axioms externalGreenSeventh
