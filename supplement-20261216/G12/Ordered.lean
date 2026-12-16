import G12.Swap

noncomputable section
namespace G12.Finite
open Finset Matrix
open scoped BigOperators ComplexConjugate Classical ComplexOrder

abbrev E (ι : Type) [LinearOrder ι] := {p : ι × ι // p.1 < p.2}

section
variable {ι M : Type} [LinearOrder ι] [Fintype ι] [AddCommMonoid M]

lemma sum_lt (g : ι → ι → M) :
    (∑ e : E ι, g e.val.1 e.val.2) =
    ∑ i : ι, ∑ j : ι, if i < j then g i j else 0 := by
  let S := univ.filter (fun p : ι × ι => p.1 < p.2)
  have h (p : ι × ι) : p ∈ S ↔ p.1 < p.2 := by simp [S]
  rw [← Finset.sum_subtype (p:= fun p : ι × ι => p.1 < p.2) S h (fun p => g p.1 p.2)]
  simp only [S, Finset.sum_filter, Fintype.sum_prod_type]

lemma sum_ordered (g : ι → ι → M) :
    (∑ i, ∑ j, g i j) = (∑ i, g i i) +
      ∑ e : E ι, (g e.val.1 e.val.2 + g e.val.2 e.val.1) := by
  have h (i : ι) : g i i = ∑ j, if i = j then g i j else 0 :=
    (Fintype.sum_ite_eq i (g i)).symm
  rw [sum_add_distrib, sum_lt g, sum_lt (fun i j => g j i), sum_comm
    (f:=fun i j => if i < j then g j i else 0), ← sum_add_distrib, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, ← sum_add_distrib, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with l|e|l
  · simp [l,l.ne,l.not_gt]
  · simp [e]
  · simp [l,l.ne',l.not_gt]
end

variable {G : Type} [AddCommGroup G] [Fintype G]

def u (f : G → ℝ) (i : Dual G) : ℝ := if i=0 then 0 else ‖ft f i‖

end G12.Finite
