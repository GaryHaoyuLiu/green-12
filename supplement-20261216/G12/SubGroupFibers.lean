import G12.GraphLabels
import Mathlib.GroupTheory.Index
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.SubGroupFibers
open G12.GraphReduction Finset
open scoped Classical
variable {K : Type} [AddCommGroup K] [Fintype K]

abbrev codomain (S : E → AddSubgroup K) := (e : E) → K ⧸ S e

def constraints (S : E → AddSubgroup K) : Grid K →+ codomain S where
  toFun p e := QuotientAddGroup.mk' (S e) (lab p e)
  map_zero' := by funext e; simp [lab]
  map_add' p q := by
    funext e
    change QuotientAddGroup.mk' (S e) (lab (p+q) e) =
      QuotientAddGroup.mk' (S e) (lab p e) + QuotientAddGroup.mk' (S e) (lab q e)
    rw [← map_add]
    congr 1
    simp only [lab,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    abel

lemma mem_ker (S : E → AddSubgroup K) (p : Grid K) :
    p ∈ (constraints S).ker ↔ ∀ e, lab p e ∈ S e := by
  change constraints S p = 0 ↔ _
  rw [funext_iff]
  exact forall_congr' fun e => by
    change QuotientAddGroup.mk' (S e) (lab p e) = 0 ↔ _
    simp

theorem card_main (S : E → AddSubgroup K) :
    Nat.card (Grid K) ≤
      Nat.card {p : Grid K // ∀ e, lab p e ∈ S e} * ∏ e, (S e).index := by
  let f := constraints S
  have hEquiv : Nat.card f.ker = Nat.card {p : Grid K // ∀ e, lab p e ∈ S e} :=
    Nat.card_congr (Equiv.subtypeEquivRight (mem_ker S))
  have hr : f.ker.index ≤ ∏ e,(S e).index := by
    rw [AddSubgroup.index_ker]
    have t := Nat.card_le_card_of_injective
      (fun q : f.range => (q : codomain S)) Subtype.val_injective
    unfold codomain at t
    rw [Nat.card_pi] at t
    exact t
  rw [← f.ker.card_mul_index, ← hEquiv]
  exact Nat.mul_le_mul_left _ hr

theorem density (S : E → AddSubgroup K) :
    (∏ e, (Nat.card (S e) : ℝ) / Nat.card K) ≤
      (Nat.card {p : Grid K // ∀ e, lab p e ∈ S e} : ℝ) / Nat.card (Grid K) := by
  have hc (e : E) : (Nat.card (S e) : ℝ) / Nat.card K = (↑(S e).index)⁻¹ := by
    have hk : 0 < (Nat.card K : ℝ) := by exact_mod_cast Nat.card_pos
    have he : (Nat.card (S e) : ℝ) * ↑(S e).index = (Nat.card K : ℝ) := by
      exact_mod_cast (S e).card_mul_index
    have hi : (↑(S e).index : ℝ) ≠ 0 := by
      intro h; rw [h,mul_zero] at he; linarith
    field_simp
    exact he
  have hn : 0 < (Nat.card (Grid K) : ℝ) := by exact_mod_cast Nat.card_pos
  have hi : 0 < (∏ e : E, (↑(S e).index : ℝ)) := by
    apply prod_pos
    intro e _
    exact_mod_cast Nat.pos_of_ne_zero ((S e).index_ne_zero_of_finite)
  simp_rw [hc]
  rw [Finset.prod_inv_distrib, inv_eq_one_div, div_le_div_iff₀ hi hn, one_mul]
  exact_mod_cast card_main S

#print axioms card_main
#print axioms density
end G12.SubGroupFibers

