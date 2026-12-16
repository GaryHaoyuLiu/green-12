import G12.RootBlockNine
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.RootAdjacent
open G12.Slice G12.RootBlock
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]

def ATriple (W : K → J → ℝ) (y v t : J) : ℝ := av fun x => W x y * W x v * W x t

def AProb (w : I → J → ℝ) (W : K → J → ℝ) : ℝ :=
  av fun y => av fun v => av fun t =>
    NMass w y * NMass w t * NPair w y v * NPair w t v * ATriple W y v t

def AInner (w : I → J → ℝ) (W : K → J → ℝ) (x : K) : ℝ :=
  av fun y => av fun v => NMass w y * NPair w y v * W x y * W x v

theorem adjacent_pointwise_cs (w : I → J → ℝ) (W : K → J → ℝ) (p : ℝ)
    (hw : ∀ x y, 0 ≤ W x y) (hW : ∀ x, (av fun y => W x y) = p) :
    (av fun x => (AInner w W x)^2) ≤ p * AProb w W := by
  let g := NMass w
  let P := NPair w
  let L (x : K) (v y : J) := g y * P y v * W x y
  let b (x : K) (v : J) := av fun y => L x v y
  have eqInner (x : K) : AInner w W x = av fun v => W x v * b x v := by
    unfold AInner
    rw [G12.Slice.comm]
    apply cong; intro v
    unfold b
    rw [← left]
    exact cong fun y => by unfold L g P; ring
  let C (x : K) (y v t : J) := W x v * (L x v y * L x v t)
  have eqProb : (av fun x => av fun v => W x v * (b x v)^2) = AProb w W := by
    have he (x : K) (v : J) : W x v * (b x v)^2 =
       av fun y => av fun t => C x y v t := by
      unfold b C
      rw [sq,← factor,← left]
      exact cong fun y => by rw [← left]
    simp only [he]
    rw [show (av fun x => av fun v => av fun y => av fun t => C x y v t) =
        av (fun x => av fun y => av fun v => av fun t => C x y v t) from
        cong fun x => G12.Slice.comm _, G12.Slice.comm]
    unfold AProb
    apply cong; intro y
    rw [G12.Slice.comm]
    apply cong; intro v
    rw [G12.Slice.comm]
    apply cong; intro t
    unfold ATriple
    rw [← left]
    exact cong fun x => by unfold C L g P; ring
  rw [←eqProb,←left]
  apply mono; intro x
  rw [eqInner]
  simpa only [hW] using wcs (W x) (b x) (hw x)

#print axioms adjacent_pointwise_cs
end G12.RootAdjacent

