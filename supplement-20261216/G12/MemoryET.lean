import G12.MemoryFinal
import G12.TypeOrbit
noncomputable section
namespace G12.Memory
open Finset Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n]
variable (W : n → n → ℝ)

theorem deg_invariant (r c : Equiv.Perm n)
    (hr : ∀ x a, W (r x) (c a) = W x a) (x a : n) :
    Rect.deg W (r x,c a) = Rect.deg W (x,a) := by
  unfold Rect.deg
  rw [← (Equiv.prodCongr r c).sum_comp (fun j => Rect.kern W (r x,c a) j * Rect.mass W j)]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp [Rect.kern, Rect.mass,hr]

theorem pos_deg_of_edge (hw : ∀ x a, 0 ≤ W x a) (x a : n) (hp : 0 < W x a) :
    0 < Rect.deg W (x,a) := by
  letI : Nonempty n := ⟨x⟩
  unfold Rect.deg
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => Rect.kern W (x,a) j * Rect.mass W j)
    (fun i _ => mul_nonneg (Rect.kern_nonneg W hw _ _) (Rect.mass_nonneg W hw _)) (mem_univ (x,a)))
  simp only [Rect.kern,Rect.mass]
  positivity

end G12.Memory

namespace G12.Finite
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]
theorem edgeRegular_of_ET (A : Finset G) (ha : A.Nonempty) (h : TypeOrbit.ET A) :
    ∃ d > 0, Memory.edgeRegular (host (dens A)) d := by
  let x := ha.choose
  let W := host (dens A)
  have e : x+0 ∈ A := by simpa [x] using ha.choose_spec
  have nn : ∀ a b, 0 ≤ W a b := fun _ _ => densNN A _
  have pp : 0 < W x 0 := by
    have ex : x ∈ A := by simpa using e
    simp only [W,host,add_zero,dens,if_pos ex]
    have hd : 0 < (Fintype.card G:ℝ) := by
      letI : Nonempty G := ⟨x⟩
      positivity
    have hh : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
    exact div_pos hd hh
  refine ⟨Rect.deg W (x,0), Memory.pos_deg_of_edge W nn x 0 pp,?_⟩
  intro u v huv
  have hv : u+v ∈ A := by
    by_contra hv
    exact huv (by simp [host,dens,hv])
  obtain ⟨r,c,hr,hc,hw⟩ := h x 0 u v e hv
  have hrw (i j : G) : W (r i) (c j) = W i j := by
    simp [W,host,dens,hw i j]
  have hdeg := Memory.deg_invariant W r c hrw x 0
  simpa [hr,hc] using hdeg

#print axioms edgeRegular_of_ET
end G12.Finite

