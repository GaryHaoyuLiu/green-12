import G12.CriticalPair
import G12.CriticalSquare
namespace G12.Critical
open Finset G12.GraphReduction Module
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]


def rev (x : I → V) (i : I) := x (-i)

lemma rev_verts (x : I → V) : verts (rev x) = verts x := by
  ext v
  constructor
  · intro h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact vert_mem x (-i)
  · intro h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact mem_image.mpr ⟨-i,mem_univ _,by simp [rev]⟩

lemma rev_edges_le (x y : I → V) : edges (rev y) (rev x) ⊆ edges x y := by
  intro v hv
  obtain ⟨e,_,rfl⟩ := mem_image.mp hv
  have he := (by decide +kernel : ∀ a:E, col (-(col a),a.2) = -a.1) e
  exact mem_image.mpr ⟨(-(col e),e.2),mem_univ _,by simp only [he,rev,add_comm]⟩

lemma slope_bound (x y : I → V) (hx : ∀ i, x i ∉ lin (verts y))
    (hn : 7 ≤ rank (verts x ∪ verts y)) :
    (rank (verts y) = 5 →
       10 + 7 * (rank (verts x ∪ verts y) - 5) ≤ 3 * (edges x y).card) ∧
    (rank (verts y) = 4 →
       10 + 4 * (rank (verts x ∪ verts y) - 4) ≤ 3 * (edges x y).card) := by
  have h1 := total_rank x y
  have h2 := rank_verts_le y
  have h := slope x y hx (by omega)
  constructor <;> intro e <;> rw [e] at h <;> omega

theorem strict_rank (x y : I → V)
    (hx : ∀ i, x i ∉ lin (verts y)) (hy : ∀ i, y i ∉ lin (verts x))
    (hnx : ∃ i j, x i ≠ x j) (hny : ∃ i j, y i ≠ y j)
    (hc : (edges x y).card < 15) :
    5 * rank (verts x ∪ verts y) < 20 + 2 * (edges x y).card := by
  have hr := rank_le (edges x y)
  have hmin := rank_edges x y
  by_cases hh : 7 ≤ rank (verts x ∪ verts y)
  · have ha := rank_verts_le x
    have hb := rank_verts_le y
    have ht := rank_union (verts x) (verts y)
    have hxy := slope_bound x y hx hh
    have hy' : ∀ i, rev y i ∉ lin (verts (rev x)) := by
      intro i; rw [rev_verts]; exact hy (-i)
    have hyx := slope_bound (rev y) (rev x) hy' (by rw [rev_verts,rev_verts,union_comm]; exact hh)
    rw [rev_verts,rev_verts, union_comm (verts y)] at hyx
    have hem := card_le_card (rev_edges_le x y)
    have hp := pure x y
    omega
  · have h6 := square_rank x y hnx hny
    omega

#print axioms strict_rank
end
end G12.Critical

