import G12.CriticalSpan
namespace G12.Critical
open Finset G12.GraphReduction Module
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]


lemma rank_edges (x y : I → V) :
    rank (verts x ∪ verts y) ≤ rank (edges x y) + 1 := by
  let t := insert (x 0) (edges x y)
  have h (e : E) : x e.1 + y (col e) ∈ lin t := lin_mem (mem_insert_of_mem (edge_mem x y _))
  have ho : x 0 ∈ lin t := lin_mem (mem_insert_self _ _)
  have hx (i : I) : x i ∈ lin t := by
    obtain ⟨d,d',he⟩ := overlap 0 i
    have h' : x 0 + y (col (0,d)) ∈ lin t := h (0,d)
    rw [he] at h'
    have hh : y (col (i,d')) ∈ lin t := by simpa using (lin t).sub_mem h' ho
    simpa using (lin t).sub_mem (h (i,d')) hh
  have hy (j : I) : y j ∈ lin t := by
    have hm : x j + y j ∈ lin t := by
      have e : col (j,0) = j := by revert j; decide +kernel
      simpa only [e] using h (j,0)
    simpa using (lin t).sub_mem hm (hx j)
  have hu : rank (verts x ∪ verts y) ≤ rank t := by
    apply rank_mono
    intro v hv
    rcases mem_union.mp hv with h'|h'
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
      exact hx i
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h'
      exact hy j
  rw [show t = edges x y ∪ {x 0} by simp [t]] at hu
  have hs := rank_le ({x 0} : Finset V)
  rw [card_singleton] at hs
  exact hu.trans ((rank_union _ _).trans (Nat.add_le_add_left hs _))

lemma square_save (s : Finset V) {a b c d : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (eq : a + d = b + c) (hne : b ≠ a) (hne' : c ≠ a) :
    rank s + 1 ≤ s.card := by
  let t := s.erase a
  have hb' : b ∈ lin t := lin_mem (mem_erase.mpr ⟨hne,hb⟩)
  have hc' : c ∈ lin t := lin_mem (mem_erase.mpr ⟨hne',hc⟩)
  have ha' : a ∈ lin t := by
    by_cases e : d = a
    · rw [e,← two_smul K] at eq
      have h : (2:K) • a ∈ lin t := eq.symm ▸ (lin t).add_mem hb' hc'
      simpa only [inv_smul_smul₀ (show (2:K)≠0 from by decide)] using
        (lin t).smul_mem ((2:K)⁻¹) h
    · have h : d ∈ lin t := lin_mem (mem_erase.mpr ⟨e,hd⟩)
      have u := (lin t).sub_mem ((lin t).add_mem hb' hc') h
      rwa [← eq,add_sub_cancel_right] at u
  have hh : rank s ≤ rank t := by
    apply rank_mono
    intro u hu
    by_cases e : u=a
    · exact e.symm ▸ ha'
    exact lin_mem (mem_erase.mpr ⟨e,hu⟩)
  have hc'' : t.card + 1 = s.card := card_erase_add_one ha
  have hm := rank_le t
  omega

lemma find_change (x : I → V) (hx : ∃ i j, x i ≠ x j) (v : V) (hv : v ∈ verts x) :
    ∃ i, x i = v ∧ x (i+1) ≠ v := by
  have aux : ∀ f : I → Bool, (∃ i, f i = true) → (∃ j, f j = false) →
      ∃ i, f i = true ∧ f (i+1) = false := by decide +kernel
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have hne : ∃ j, x j ≠ x i := by
    obtain ⟨j,k,h⟩ := hx
    by_contra! hn
    exact h ((hn j).trans (hn k).symm)
  obtain ⟨j,hj⟩ := hne
  simpa only [decide_eq_true_eq,decide_eq_false_iff_not] using
    aux (fun k => decide (x k = x i)) ⟨i,by simp⟩ ⟨j,by simp [hj]⟩

lemma square_rank (x y : I → V) (hx : ∃ i j, x i ≠ x j) (hy : ∃ i j, y i ≠ y j)
    (hr : 6 ≤ rank (verts x ∪ verts y)) :
    rank (verts x ∪ verts y) ≤ (edges x y).card := by
  let S := univ.filter (fun i : I => x i ≠ x (i+1))
  have hh : ∃ i : I, x i ≠ x (i+1) ∧ y (i+1) ≠ y (i+2) := by
    by_contra! he
    have hs : (verts x).card ≤ S.card := by
      apply card_le_card_of_surjOn x
      intro v hv
      obtain ⟨i,hi,hj⟩ := find_change x hx v hv
      exact ⟨i,mem_filter.mpr ⟨mem_univ _, by rw [hi]; exact Ne.symm hj⟩,hi⟩
    have ht : (verts y).card ≤ (univ \ S).card := by
      apply card_le_card_of_surjOn (fun i => y (i+1))
      intro v hv
      obtain ⟨i,hi,hj⟩ := find_change y hy v hv
      have e₁ : (i-1)+1=i := sub_add_cancel _ _
      have e₂ : (i-1)+2=i+1 := (by decide +kernel : ∀ j : I, (j-1)+2=j+1) i
      refine ⟨i-1,mem_sdiff.mpr ⟨mem_univ _,?_⟩, by simpa [e₁]⟩
      intro h
      have h' := he _ (mem_filter.mp h).2
      rw [e₁,e₂,hi] at h'
      exact hj h'.symm
    have hc := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, show Fintype.card I=5 by rfl] at hc
    have hle := (rank_le (verts x ∪ verts y)).trans (card_union_le _ _)
    omega
  obtain ⟨i,hx',hy'⟩ := hh
  have he : col (i,1) = i+1 ∧ col (i,2)=i+2 ∧ col (i+1,0)=i+1 ∧ col (i+1,1)=i+2 :=
    (by decide +kernel : ∀ j:I, col (j,1) = j+1 ∧ col (j,2)=j+2 ∧ col (j+1,0)=j+1 ∧ col (j+1,1)=j+2) i
  apply (rank_edges x y).trans
  exact square_save (edges x y)
    (show x i + y (i+1) ∈ _ by rw [← he.1]; exact edge_mem x y (i,1))
    (show x i + y (i+2) ∈ _ by rw [← he.2.1]; exact edge_mem x y (i,2))
    (show x (i+1) + y (i+1) ∈ _ by simpa only [he.2.2.1] using edge_mem x y (i+1,0))
    (show x (i+1) + y (i+2) ∈ _ by simpa only [he.2.2.2] using edge_mem x y (i+1,1))
    (by abel) (fun e => hy' (add_left_cancel e).symm) (fun e => hx' (add_right_cancel e).symm)

#print axioms square_rank
end
end G12.Critical

