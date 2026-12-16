import G12
/- An external statement using natural-number residues, a finite offset,
a subtype cardinality, and no import from a theorem-specific namespace. -/
open scoped Classical
namespace Independent
theorem comparison {G : Type} [AddCommGroup G] [Fintype G] (A : Finset G)
    (h : Nat.card G ≤ 7 * A.card) :
    A.card ^ 15 ≤ Nat.card G ^ 5 *
      Nat.card {p : (Fin 5 → G) × (Fin 5 → G) //
        ∀ (i : Fin 5) (d : Fin 3),
          p.1 i + p.2 ⟨(i.val + d.val) % 5, Nat.mod_lt _ (by decide)⟩ ∈ A} := by
  rw [Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine (G12.green12_one_seventh A h).trans ?_
  rw [← Fintype.card_subtype]
  refine le_of_eq (congrArg (fun k : ℕ => Fintype.card G ^ 5 * k) (Fintype.card_congr ?_))
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro p
  simp only [Equiv.refl_apply, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl
#print axioms comparison
#check comparison

theorem singleton_count :
    Nat.card {p : (Fin 5 → ZMod 7) × (Fin 5 → ZMod 7) //
      ∀ i : Fin 5, p.1 i + p.2 i ∈ ({0} : Finset (ZMod 7)) ∧
        p.1 i + p.2 (i+1) ∈ ({0} : Finset (ZMod 7)) ∧
        p.1 i + p.2 (i+2) ∈ ({0} : Finset (ZMod 7))} = 7 := by
  rw [Nat.card_eq_fintype_card]
  trans Fintype.card (ZMod 7)
  · apply Fintype.card_congr
    refine ⟨fun p => p.val.1 0, fun a => ⟨(fun _ => a, fun _ => -a), by simp⟩, ?_, fun _ => rfl⟩
    rintro ⟨⟨x,y⟩,h⟩
    simp only [Finset.mem_singleton] at h
    have eqn (i : Fin 5) : x i = x (i+1) :=
      add_right_cancel ((h i).2.1.trans (h (i+1)).1.symm)
    have heq (i : Fin 5) : x 0 = x i := by
      have h1 : x 0 = x 1 := eqn 0
      have h2 : x 0 = x 2 := h1.trans (eqn 1)
      have h3 : x 0 = x 3 := h2.trans (eqn 2)
      have h4 : x 0 = x 4 := h3.trans (eqn 3)
      exact (show ∀ j : Fin 5, x 0 = x j by
        simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
        exact ⟨True.intro,h1,h2,h3,h4⟩) i
    refine Subtype.ext (Prod.ext (funext heq) (funext ?_))
    intro i
    change -(x 0) = y i
    rw [heq i]
    exact neg_eq_of_add_eq_zero_right (h i).1
  · exact ZMod.card 7
#print axioms singleton_count
#check singleton_count
theorem strict_example :
    Nat.card (ZMod 7) = 7 * ({0} : Finset (ZMod 7)).card ∧
    ({0} : Finset (ZMod 7)).card ^ 15 < Nat.card (ZMod 7) ^ 5 *
    Nat.card {p : (Fin 5 → ZMod 7) × (Fin 5 → ZMod 7) //
      ∀ i : Fin 5, p.1 i + p.2 i ∈ ({0} : Finset (ZMod 7)) ∧
        p.1 i + p.2 (i+1) ∈ ({0} : Finset (ZMod 7)) ∧
        p.1 i + p.2 (i+2) ∈ ({0} : Finset (ZMod 7))} := by
  rw [singleton_count, Nat.card_eq_fintype_card, ZMod.card, Finset.card_singleton]
  decide
#print axioms strict_example
#check strict_example
end Independent
