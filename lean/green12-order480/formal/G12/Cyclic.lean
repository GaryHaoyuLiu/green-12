import G12.Count

noncomputable section
namespace G12
open Finset
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Ten independent coordinates; the three edges at each row use addition modulo five. -/
def cyclicCount (A : Finset G) : ℕ :=
  (univ.filter fun p : (Fin 5 → G) × (Fin 5 → G) =>
    ∀ i : Fin 5, p.1 i + p.2 i ∈ A ∧ p.1 i + p.2 (i+1) ∈ A ∧ p.1 i + p.2 (i+2) ∈ A).card

def reorder (M : Type) : (Fin 5 → M) ≃ Green.Five M where
  toFun x := (x 0, x 1, x 2, x 3, x 4)
  invFun y := ![y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2]
  left_inv x := by
    apply funext
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  right_inv _ := rfl

theorem cyclic_eq (A : Finset G) : cyclicCount A = G12.Finite.labelledCount A := by
  unfold cyclicCount G12.Finite.labelledCount
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.prodCongr (reorder G) (reorder G)) ?_
  intro x
  simp only [reorder, Green.valid, G12.Finite.rel, 
    Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, and_assoc]
  rfl

end G12
#print axioms G12.cyclic_eq
