import G12.CriticalSpan
namespace G12.Critical
open Finset G12.GraphReduction Module
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def collapse (p : I × I) (i : I) := if i = p.1 then p.2 else i

def projected (p q : I × I) : Finset (I × I) :=
  univ.image (fun e : E => (collapse p e.1, collapse q (col e)))

set_option maxHeartbeats 6000000 in
lemma projected_card (p q : I × I) : 11 ≤ (projected p q).card := by
  revert p q
  decide +kernel

lemma obtain_collapse (x : I → V) (hx : 4 ≤ (verts x).card) :
    ∃ p : I × I, ∀ i j, x i = x j → collapse p i = collapse p j := by
  by_cases hinj : Function.Injective x
  · exact ⟨(0,0),fun i j he => congrArg _ (hinj he)⟩
  unfold Function.Injective at hinj
  push Not at hinj
  obtain ⟨i,j,hxj,hij⟩ := hinj
  let t := (univ : Finset I).erase i
  have hin (k : I) : collapse (i,j) k ∈ t := by
    simp [collapse,t]
    split <;> simp_all [Ne.symm hij]
  have he (k : I) : x (collapse (i,j) k) = x k := by
    by_cases hk : k=i <;> simp [hk,collapse,hxj]
  have hv : verts x ⊆ t.image x := by
    intro v h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,hin k,he k⟩
  have ht : t.card = 4 := by rw [show t = univ.erase i from rfl,card_erase_of_mem (mem_univ _),card_univ];rfl
  have hi : Set.InjOn x (t:Set I) := card_image_iff.mp <|
    Nat.le_antisymm card_image_le (ht.le.trans (hx.trans (card_le_card hv)))
  refine ⟨(i,j), fun k l e => hi (hin k) (hin l) ?_⟩
  rw [he,he,e]


lemma pure (x y : I → V) (hx : rank (verts x) = 4) (hy : rank (verts y) = 4)
    (ht : rank (verts x ∪ verts y) = 8) : 11 ≤ (edges x y).card := by
  have hd : lin (verts x) ⊓ lin (verts y) = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (lin (verts x)) (lin (verts y))
    rw [show rank (verts x ∪ verts y) = finrank K ↥(lin (verts x) ⊔ lin (verts y)) by
      unfold rank lin;rw [coe_union,Submodule.span_union]] at ht
    unfold rank at hx hy
    omega
  have sep (i j a b : I) (h : x i + y a = x j + y b) : x i = x j ∧ y a = y b := by
    have e : x i - x j = y b - y a := by apply sub_eq_sub_iff_add_eq_add.mpr;rw [h,add_comm]
    have hm : x i - x j ∈ lin (verts x) ⊓ lin (verts y) :=
      ⟨(lin (verts x)).sub_mem (lin_mem (vert_mem _ _)) (lin_mem (vert_mem _ _)),
       e.symm ▸ (lin (verts y)).sub_mem (lin_mem (vert_mem _ _)) (lin_mem (vert_mem _ _))⟩
    rw [hd,Submodule.mem_bot] at hm
    exact ⟨sub_eq_zero.mp hm,(sub_eq_zero.mp (e.symm.trans hm)).symm⟩
  obtain ⟨p,hp⟩ := obtain_collapse x (hx.ge.trans (rank_le _))
  obtain ⟨q,hq⟩ := obtain_collapse y (hy.ge.trans (rank_le _))
  have hh (a : V) : ∃ e : E, a ∈ edges x y → x e.1 + y (col e) = a := by
    by_cases ha : a ∈ edges x y
    · obtain ⟨e,_,rfl⟩ := mem_image.mp ha
      exact ⟨e,fun _ => rfl⟩
    · exact ⟨(0,0), fun h => (ha h).elim⟩
  choose f hf using hh
  apply (projected_card p q).trans
  apply card_le_card_of_surjOn (fun a => (collapse p (f a).1,collapse q (col (f a))))
  intro a ha
  obtain ⟨e,_,rfl⟩ := mem_image.mp ha
  have he := edge_mem x y e
  obtain ⟨e₁,e₂⟩ := sep _ _ _ _ (hf _ he)
  exact ⟨_,he,Prod.ext (hp _ _ e₁) (hq _ _ e₂)⟩

#print axioms pure
end
end G12.Critical

