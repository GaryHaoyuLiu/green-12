import G12.CriticalRank
namespace G12.Critical
open Finset G12.GraphReduction Module
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]


abbrev H (d : ℕ) := Fin d → K
abbrev Pat := E → E → Bool

variable {D : Type} [AddCommGroup D]
def pat (s : Grid D) : Pat := fun e e' => decide (lab s e = lab s e')
def agrees (P : Pat) (s : Grid D) : Prop := ∀ e e', P e e' = true → lab s e = lab s e'
abbrev Family (P : Pat) (D : Type) [AddCommGroup D] := {s : Grid D // agrees P s}
def good (s : Grid D) := (∃ i j, s.1 i ≠ s.1 j) ∧ (∃ i j, s.2 i ≠ s.2 j)
def M (s : Grid D) := (univ.image (lab s)).card
def X (P : Pat) (i : I) (s : Family P K) : K := s.val.1 i
def Y (P : Pat) (i : I) (s : Family P K) : K := s.val.2 i
def both (x y : I → V) := verts x ∪ verts y
lemma both_l (x y : I → V) (i : I) : x i ∈ lin (both x y) :=
  lin_mem (mem_union_left _ (vert_mem _ _))
lemma both_r (x y : I → V) (i : I) : y i ∈ lin (both x y) :=
  lin_mem (mem_union_right _ (vert_mem _ _))
def coord (P : Pat) := both (X P) (Y P)
def dim (P : Pat) := rank (coord P)

lemma scalar_card (P : Pat) : Fintype.card (Family P K) ≤ 3 ^ dim P := by
  let U := lin (coord P)
  let B := Module.finBasis K U
  let F : Family P K → (Fin (dim P) → K) := fun s i => (B i).val s
  have hi : Function.Injective F := by
    intro s t h
    let ev (w : Family P K) : U →ₗ[K] K :=
      {toFun := fun z => z.val w, map_add' := by intros; rfl, map_smul' := by intros; rfl}
    have he : ev s = ev t := B.ext fun i => congrFun h i
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact DFunLike.congr_fun he ⟨X P i,both_l (X P) (Y P) i⟩
    · funext i
      exact DFunLike.congr_fun he ⟨Y P i,both_r (X P) (Y P) i⟩
  have hl := Fintype.card_le_of_injective F hi
  rwa [Fintype.card_fun,Fintype.card_fin,show Fintype.card K = 3 from ZMod.card 3] at hl

lemma find_vert (x : I → V) (v : V) (h : v ∈ verts x) : ∃ j, x j=v := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨i,rfl⟩

lemma find_edge (x y : I → V) (v : V) (h : v ∈ edges x y) : ∃ e:E, x e.1 + y (col e) = v := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp h
  exact ⟨e,rfl⟩

lemma x_not (P : Pat) (i : I) : X P i ∉ lin (verts (Y P)) := by
  let t : Family P K := ⟨(fun _ => 1,fun _ => 0),fun _ _ _ => rfl⟩
  let ev : (Family P K → K) →ₗ[K] K := LinearMap.proj t
  have he : lin (verts (Y P)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    intro v hv
    change v ∈ verts (Y P) at hv
    obtain ⟨j,rfl⟩ := find_vert _ _ hv
    exact LinearMap.mem_ker.mpr rfl
  intro h
  exact one_ne_zero (α:=K) (LinearMap.mem_ker.mp (he h))

lemma y_not (P : Pat) (i : I) : Y P i ∉ lin (verts (X P)) := by
  let t : Family P K := ⟨(fun _ => 0,fun _ => 1),fun _ _ _ => rfl⟩
  let ev : (Family P K → K) →ₗ[K] K := LinearMap.proj t
  have he : lin (verts (X P)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    intro v hv
    change v ∈ verts (X P) at hv
    obtain ⟨j,rfl⟩ := find_vert _ _ hv
    exact LinearMap.mem_ker.mpr rfl
  intro h
  exact one_ne_zero (α:=K) (LinearMap.mem_ker.mp (he h))

lemma edge_card (s : Grid D) : (edges (X (pat s)) (Y (pat s))).card ≤ M s := by
  have hf (d : D) : ∃ e : E, d ∈ univ.image (lab s) → lab s e = d := by
    by_cases hd : d ∈ univ.image (lab s)
    · obtain ⟨e,_,rfl⟩ := mem_image.mp hd
      exact ⟨e,fun _ => rfl⟩
    exact ⟨(0,0),fun h => (hd h).elim⟩
  choose f he using hf
  apply card_le_card_of_surjOn (fun d => X (pat s) (f d).1 + Y (pat s) (col (f d)))
  intro v hv
  change v ∈ edges (X (pat s)) (Y (pat s)) at hv
  obtain ⟨e,rfl⟩ := find_edge _ _ _ hv
  have hm : lab s e ∈ univ.image (lab s) := mem_image.mpr ⟨e,mem_univ _,rfl⟩
  refine ⟨_,hm,funext fun t => t.property (f (lab s e)) e ?_⟩
  exact decide_eq_true (he _ hm)

lemma pat_eq (s : Grid D) (e f : E) : pat s e f = true ↔ lab s e = lab s f := by simp only [pat,decide_eq_true_eq]
lemma M_lt (s : Grid D) (hc : ¬Function.Injective (lab s)) : M s < 15 := by
  have h := card_image_le (s:=(univ:Finset E)) (f:=lab s)
  have hne : (univ.image (lab s)).card ≠ (univ : Finset E).card :=
    fun h' => hc (fun e f eq => card_image_iff.mp h' (mem_univ _) (mem_univ _) eq)
  exact lt_of_le_of_ne h hne
variable {n : ℕ}
def component (s : Grid (H n)) (i : Fin n) : Grid K :=
  (fun j => s.1 j i,fun j => s.2 j i)

lemma component_lab (s : Grid (H n)) (i : Fin n) (e : E) :
    lab (component s i) e = lab s e i := rfl

def scalar (s : Grid (H n)) (i : Fin n) : Family (pat s) K :=
  ⟨component s i, fun a b h => congrFun ((pat_eq s a b).mp h) i⟩

set_option maxHeartbeats 800000 in
lemma proper_dim (s : Grid (H n)) (hs : good s) (hc : ¬Function.Injective (lab s)) :
    5 * dim (pat s) < 20 + 2 * M s := by
  obtain ⟨⟨i,j,hx⟩,⟨a,b,hy⟩⟩ := hs
  have hn := M_lt s hc
  have h₁ : X (pat s) i ≠ X (pat s) j := fun eq => hx (funext fun w => congrFun eq (scalar s w))
  have h₂ : Y (pat s) a ≠ Y (pat s) b := fun eq => hy (funext fun w => congrFun eq (scalar s w))
  exact lt_of_lt_of_le (strict_rank (V:=Family (pat s) K → K) (X (pat s)) (Y (pat s)) (x_not (pat s)) (y_not (pat s)) ⟨i,j,h₁⟩ ⟨a,b,h₂⟩
    ((edge_card s).trans_lt hn)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (edge_card s)) _)

def split (P : Pat) : Family P (H n) → (Fin n → Family P K) :=
  fun s i => ⟨component s.val i,fun e e' h => congrFun (s.property e e' h) i⟩

lemma family_bound (P : Pat) (n : ℕ) :
    Fintype.card (Family P (H n)) ≤ (3 ^ dim P)^n := by
  have hi : Function.Injective (split (n:=n) P) := by
    intro s t h
    apply Subtype.ext
    apply Prod.ext
    · funext i j; exact congrFun (congrArg (fun u => u.val.1) (congrFun h j)) i
    · funext i j; exact congrFun (congrArg (fun u => u.val.2) (congrFun h j)) i
  have he := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_fin] at he
  exact he.trans (Nat.pow_le_pow_left (scalar_card P) _)

#print axioms proper_dim
#print axioms family_bound
end
end G12.Critical

