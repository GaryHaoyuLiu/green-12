import Mathlib.Algebra.Field.ZMod
import G12.GraphSample

namespace G12.Critical
open Finset G12.GraphReduction Module
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option linter.unusedSectionVars false
abbrev K := ZMod 3

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
def verts (x : I → V) := univ.image x
def edges (x y : I → V) := univ.image (fun e : E => x e.1 + y (col e))
def lin (s : Finset V) := Submodule.span K (s : Set V)
def rank (s : Finset V) := finrank K (lin s)

lemma rank_le (s : Finset V) : rank s ≤ s.card :=
  finrank_span_finset_le_card s

lemma rank_mono {s t : Finset V} (h : ∀ u ∈ s, u ∈ lin t) : rank s ≤ rank t :=
  Submodule.finrank_mono (Submodule.span_le.mpr (fun _ hu => h _ hu))

lemma lin_mem {s : Finset V} {v : V} (h : v ∈ s) : v ∈ lin s :=
  Submodule.subset_span h

lemma vert_mem (x : I → V) (i : I) : x i ∈ verts x :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma edge_mem (x y : I → V) (e : E) : x e.1 + y (col e) ∈ edges x y :=
  mem_image.mpr ⟨e,mem_univ _,rfl⟩

lemma verts_le (x : I → V) : (verts x).card ≤ 5 :=
  card_image_le.trans (by simp [I])

lemma rank_verts_le (x : I → V) : rank (verts x) ≤ 5 := (rank_le _).trans (verts_le _)

lemma rank_union (s t : Finset V) : rank (s ∪ t) ≤ rank s + rank t := by
  unfold rank lin
  rw [coe_union,Submodule.span_union]
  exact Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq _ _)

lemma rank_insert (s : Finset V) {v : V} (hv : v ∉ lin s) : rank s + 1 ≤ rank (insert v s) := by
  apply Nat.succ_le_of_lt
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono (show (s:Set V) ⊆ ↑(insert v s) from
    fun x hx => mem_insert_of_mem hx)) ?_
  intro h
  exact hv (h (lin_mem (s:=insert v s) (mem_insert_self _ _)))

def bucket (x y : I → V) (i : I) := (lin (verts y)).mkQ (x i)
def buckets (x y : I → V) := univ.image (bucket x y)

lemma total_rank (x y : I → V) :
    rank (verts x ∪ verts y) ≤ rank (verts y) + (buckets x y).card := by
  have hh (a : V ⧸ lin (verts y)) : ∃ i : I, a ∈ buckets x y → bucket x y i = a := by
    by_cases h : a ∈ buckets x y
    · obtain ⟨i,_,e⟩ := mem_image.mp h
      exact ⟨i,fun _ => e⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose rep hr using hh
  let t := (buckets x y).image (fun a => x (rep a))
  refine (rank_mono (t:=verts y ∪ t) ?_).trans ((rank_union _ _).trans
    (Nat.add_le_add_left ((rank_le t).trans card_image_le) _))
  have hy : lin (verts y) ≤ lin (verts y ∪ t) :=
    Submodule.span_mono (fun _ h => mem_union_left _ h)
  intro u hu
  rcases mem_union.mp hu with hx|hy'
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hi : bucket x y i ∈ buckets x y := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have he := hr _ hi
    have hm : x i - x (rep (bucket x y i)) ∈ lin (verts y) := by
      rw [← Submodule.ker_mkQ (lin (verts y))]
      exact LinearMap.mem_ker.mpr ((map_sub _ _ _).trans (sub_eq_zero.mpr he.symm))
    have hj : x (rep (bucket x y i)) ∈ t := mem_image.mpr ⟨_,hi,rfl⟩
    simpa using (lin (verts y ∪ t)).add_mem (hy hm) (lin_mem (mem_union_right _ hj))
  · exact hy (lin_mem hy')

def adj (S : Finset I) : Finset I := univ.filter fun j => ∃ i ∈ S, ∃ d : Fin 3, col (i,d)=j

set_option maxHeartbeats 2500000 in
lemma adj_bound (S : Finset I) (h : S.Nonempty) :
    min 5 (S.card+2) ≤ (adj S).card := by
  revert S
  decide +kernel

lemma overlap (i j : I) : ∃ d d' : Fin 3, col (i,d)=col (j,d') := by
  revert i j
  decide +kernel

def rows (x y : I → V) (a : V ⧸ lin (verts y)) := univ.filter fun i => bucket x y i = a
def labels (x y : I → V) (a : V ⧸ lin (verts y)) :=
  (edges x y).filter fun v => (lin (verts y)).mkQ v = a

lemma mem_labels (x y : I → V) {a : V ⧸ lin (verts y)} (i : I) (hi : i ∈ rows x y a) (d : Fin 3) :
    x i + y (col (i,d)) ∈ labels x y a := by
  refine mem_filter.mpr ⟨edge_mem x y (i,d),?_⟩
  have hy : (lin (verts y)).mkQ (y (col (i,d))) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact lin_mem (vert_mem _ _)
  rw [map_add,hy,add_zero]
  exact (mem_filter.mp hi).2

lemma labels_bound (x y : I → V) (hx : ∀ i, x i ∉ lin (verts y)) (a : V ⧸ lin (verts y))
    (ha : a ∈ buckets x y) :
    rank (verts y) + (adj (rows x y a)).card ≤ (labels x y a).card + 5 := by
  obtain ⟨u,_,hu⟩ := mem_image.mp ha
  have hui : u ∈ rows x y a := mem_filter.mpr ⟨mem_univ _,hu⟩
  let J := adj (rows x y a)
  let t := insert (x u) (labels x y a ∪ (univ \ J).image y)
  have hh : x u ∈ lin t := lin_mem (mem_insert_self _ _)
  have hE (i : I) (hi : i ∈ rows x y a) (d : Fin 3) : x i + y (col (i,d)) ∈ lin t :=
    lin_mem (mem_insert_of_mem (mem_union_left _ (mem_labels x y i hi d)))
  have hy (j : I) : y j ∈ lin t := by
    by_cases hj : j ∈ J
    · obtain ⟨i,hi,d,rfl⟩ := (mem_filter.mp hj).2
      obtain ⟨d₁,d₂,he⟩ := overlap u i
      have h₁ := hE u hui d₁
      rw [he] at h₁
      have h₂ : y (col (i,d₂)) ∈ lin t := by simpa using (lin t).sub_mem h₁ hh
      have h₃ : x i ∈ lin t := by simpa using (lin t).sub_mem (hE i hi d₂) h₂
      simpa using (lin t).sub_mem (hE i hi d) h₃
    · exact lin_mem (mem_insert_of_mem (mem_union_right _
        (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,hj⟩,rfl⟩)))
  have hr : rank (insert (x u) (verts y)) ≤ rank t := by
    apply rank_mono
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact hh
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact hy j
  have hcard := (rank_insert (verts y) (hx u)).trans (hr.trans (rank_le t))
  have ht : t.card ≤ (labels x y a).card + (univ \ J).card + 1 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)
  have huj := card_sdiff_add_card_eq_card (subset_univ J)
  rw [card_univ,show Fintype.card I=5 by rfl] at huj
  change rank (verts y) + J.card ≤ _
  omega

lemma sum_rows (x y : I → V) : (∑ a ∈ buckets x y, (rows x y a).card) = 5 := by
  rw [show 5 = (univ : Finset I).card by rfl]
  exact (card_eq_sum_card_fiberwise (f:=bucket x y) (t:=buckets x y)
    (s:=univ) (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩)).symm

lemma sum_labels (x y : I → V) : (∑ a ∈ buckets x y, (labels x y a).card) = (edges x y).card := by
  symm
  apply card_eq_sum_card_fiberwise
  intro v hv
  obtain ⟨⟨i,d⟩,_,rfl⟩ := mem_image.mp hv
  have hi : i ∈ rows x y (bucket x y i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [(mem_filter.mp (mem_labels x y i hi d)).2]
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma slope (x y : I → V) (hx : ∀ i, x i ∉ lin (verts y)) (hk : 2 ≤ (buckets x y).card) :
    10 + 7*(buckets x y).card + 3*rank (verts y)*(buckets x y).card ≤
    3*(edges x y).card + 15*(buckets x y).card := by
  have hf (a : V ⧸ lin (verts y)) (ha : a ∈ buckets x y) :
      2*(rows x y a).card + 7 + 3*rank (verts y) ≤ 3*(labels x y a).card + 15 := by
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    have hne : (rows x y a).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hs : (rows x y a).card < 5 := by
      by_contra! he
      have hu : rows x y a = univ := eq_of_subset_of_card_le (subset_univ _) he
      have hl : buckets x y ⊆ {a} := by
        intro b hb
        obtain ⟨j,_,rfl⟩ := mem_image.mp hb
        have hj : j ∈ rows x y a := hu.symm ▸ mem_univ j
        exact mem_singleton.mpr (mem_filter.mp hj).2
      have h' := card_le_card hl
      rw [card_singleton] at h'
      omega
    have hl := labels_bound x y hx a (mem_image.mpr ⟨i,mem_univ _,hi⟩)
    have hj := adj_bound _ hne
    have hpos := card_pos.mpr hne
    rw [min_def] at hj
    split at hj <;> omega
  have h := sum_le_sum hf
  simp only [sum_add_distrib,← mul_sum,sum_rows,sum_labels,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  linarith only [h]

#print axioms slope
end
end G12.Critical

