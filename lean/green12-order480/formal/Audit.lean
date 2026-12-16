import G12

#check G12.green12_order_480
#print axioms G12.green12_order_480
#print axioms G12.Finite.count480
#print axioms G12.Rect.tr480
#print axioms G12.green12_one_seventh
#print axioms G12.Finite.seventh
#print axioms G12.Finite.transfer_large
#print axioms G12.Finite.small_given_AB
#print axioms G12.Finite.count_iff

open scoped Classical
example {G : Type} [AddCommGroup G] [Fintype G] (A : Finset G)
    (h : Fintype.card G ≤ 480) :
    A.card ^ 15 ≤ Fintype.card G ^ 5 *
      (Finset.univ.filter fun p : (Fin 5 → G) × (Fin 5 → G) =>
        ∀ i : Fin 5, p.1 i + p.2 i ∈ A ∧ p.1 i + p.2 (i+1) ∈ A ∧ p.1 i + p.2 (i+2) ∈ A).card :=
  G12.green12_order_480 A h
