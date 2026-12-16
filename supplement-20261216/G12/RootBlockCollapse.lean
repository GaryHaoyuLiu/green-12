import G12.RootBlockLift
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.RootBlock
open G12.Slice
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def rootMoment (w : I → J → ℝ) (p y : J) : ℝ :=
  av fun v => Q w p y v * (pair w p v)^2

lemma Qcomm1 (w : I → J → ℝ) (a b c : J) : Q w a b c = Q w b a c :=
  cong fun x => by ring

lemma Qcomm2 (w : I → J → ℝ) (a b c : J) : Q w a b c = Q w a c b :=
  cong fun x => by ring

theorem duplicate_core (w : I → J → ℝ) (p y : J)
    (hw : ∀ x v, 0 ≤ w x v) (hp : (av fun x => w x p) = 1) :
    rootMoment w p y ^ 2 ≤ core w p y p := by
  let F := Q w p y
  let H (s : I × I) (v : J) := w s.1 v * w s.2 v
  let W (s : I × I) := H s p
  let C (s : I × I) := av fun v => F v * H s v
  have nnW (s : I × I) : 0 ≤ W s := mul_nonneg (hw ..) (hw ..)
  have massW : av W = 1 := by rw [G12.Chrom.avAB]; change (av fun x => av fun z => w x p*w z p) = 1; rw [factor,hp,one_mul]
  have Hsum (v : J) : (av fun s => W s * H s v) = (pair w p v)^2 := by
    rw [G12.Chrom.avAB]
    change (av fun x => av fun z => (w x p*w z p)*(w x v*w z v)) = _
    rw [show (av fun x => av fun z => (w x p*w z p)*(w x v*w z v)) =
        av (fun x => av fun z => (w x p * w x v)*(w z p*w z v)) from
        cong fun x => cong fun z => by ring, factor, sq, pair]
  have Hsum2 (v t : J) : (av fun s => W s * H s v * H s t) = (Q w p v t)^2 := by
    rw [G12.Chrom.avAB]
    change (av fun x => av fun z => (w x p*w z p)*(w x v*w z v)*(w x t*w z t)) = _
    rw [show (av fun x => av fun z => (w x p*w z p)*(w x v*w z v)*(w x t*w z t)) =
        av (fun x => av fun z => (w x p * w x v*w x t)*(w z p*w z v*w z t)) from
        cong fun x => cong fun z => by ring, factor, sq, Q]
  have hC : (av fun s => W s * C s) = rootMoment w p y := by
    unfold C rootMoment
    simp only [← left]
    rw [G12.Slice.comm]
    apply cong; intro v
    rw [← Hsum, ← left]
    exact cong fun s => by unfold F; ring
  have hC2 : (av fun s => W s * (C s)^2) = core w p y p := by
    let U (s : I × I) (v t : J) := W s * (F v * H s v) * (F t * H s t)
    have eq (s : I × I) : W s * (C s)^2 = av fun v => av fun t => U s v t := by
      unfold C U
      rw [sq,← factor, ← left]
      apply cong; intro v
      rw [← left]
      exact cong fun t => by ring
    simp only [eq]
    rw [G12.Slice.comm]
    unfold core
    apply cong; intro v
    rw [G12.Slice.comm]
    apply cong; intro t
    simp only [Qcomm1 w y p v]
    rw [← sq, ← Hsum2, ← left]
    exact cong fun s => by unfold U F; ring
  have h := wcs W C nnW
  rw [hC,hC2,massW,one_mul] at h
  exact h

lemma cs_mul (w f g : J → ℝ) (hw : ∀ y, 0 ≤ w y) :
    (av (fun y => w y * f y * g y))^2 ≤
      (av fun y => w y*(f y)^2) * (av fun y => w y*(g y)^2) := by
  have h := cs (fun y => Real.sqrt (w y)*f y) (fun y => Real.sqrt (w y)*g y)
  have e (y : J) : Real.sqrt (w y)*f y*(Real.sqrt (w y)*g y) = w y*f y*g y := by
    rw [show Real.sqrt (w y)*f y*(Real.sqrt (w y)*g y) =
      Real.sqrt (w y)^2 * f y * g y from by ring,Real.sq_sqrt (hw y)]
  simp only [e,mul_pow,Real.sq_sqrt (hw _)] at h
  exact h

theorem duplicate_moment (w : I → J → ℝ) (p : J)
    (hw : ∀ x v, 0 ≤ w x v) (hp : (av fun x => w x p) = 1)
    (hr : ∀ x, (av fun y => w x y) = 1) :
    (av (fun y => (pair w p y)^3))^3 ≤
      av (fun y => pair w p y * core w p y p) := by
  let g := pair w p
  let B := rootMoment w p
  let D := fun x => av fun v => w x v*(g v)^2
  let M := av fun y => (g y)^3
  have hg (y : J) : 0 ≤ g y := nn fun _ => mul_nonneg (hw ..) (hw ..)
  have hB (y : J) : 0 ≤ B y := nn fun _ => mul_nonneg (Qnn w hw ..) (sq_nonneg _)
  have hDa : M = av (fun x => w x p * D x) := by
    unfold D M
    simp only [← left]
    rw [G12.Slice.comm]
    apply cong; intro y
    rw [pow_succ, mul_comm]
    unfold g pair
    rw [← right]
    exact cong fun x => by ring
  have hJa : (av fun y => (g y)^2 * B y) = av (fun x => w x p * (D x)^2) := by
    unfold B rootMoment
    conv_lhs => simp only [← left]
    let L (x : I) (y v : J) := w x p * ((w x y*(g y)^2)*(w x v*(g v)^2))
    have eqL (y v : J) :
        (g y)^2 * (Q w p y v * (pair w p v)^2) = av fun x => L x y v := by
      unfold Q
      rw [← right, ← left]
      exact cong fun x => by unfold L g; ring
    simp only [eqL]
    rw [show (av fun y => av fun v => av fun x => L x y v) =
        av (fun y => av fun x => av fun v => L x y v) from cong fun y => G12.Slice.comm _,
      G12.Slice.comm]
    apply cong; intro x
    unfold L D
    simp only [left,right]
    ring
  have Jbound : M^2 ≤ av (fun y => (g y)^2 * B y) := by
    rw [hDa,hJa]
    simpa only [hp,one_mul] using wcs (fun x => w x p) D (fun x => hw x p)
  have Mn : 0 ≤ M := nn fun y => pow_nonneg (hg y) _
  have lhs : M^4 ≤ M * av (fun y => g y * (B y)^2) := by
    have b := (pow_le_pow_left₀ (sq_nonneg M) Jbound 2).trans (by simpa only [sq] using cs_mul g g B hg)
    convert b using 1
    · ring
    · unfold M
      simp only [pow_succ,pow_zero,one_mul]
      congr 1
      exact cong fun x => by ring
  change M^3 ≤ _
  rcases Mn.eq_or_lt with hs|hs
  · rw [← hs,zero_pow (by decide : 3≠0)]
    exact nn fun y => mul_nonneg (hg y) (core_nn w hw ..)
  · have h : M^3 ≤ av (fun y => g y*(B y)^2) := le_of_mul_le_mul_left
        (by convert lhs using 1; ring) hs
    exact h.trans (mono fun y => mul_le_mul_of_nonneg_left (duplicate_core w p y hw hp) (hg y))

#print axioms duplicate_core
#print axioms duplicate_moment
end G12.RootBlock

