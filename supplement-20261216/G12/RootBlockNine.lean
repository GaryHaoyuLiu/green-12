import G12.RootBlockCollapse
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.RootBlock
open G12.Slice
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def NMass (w : I → J → ℝ) (v : J) : ℝ := av fun x => w x v
def NPair (w : I → J → ℝ) (a b : J) : ℝ := av fun x => w x a * w x b
def NProb (w : I → J → ℝ) : ℝ :=
  av fun y => NMass w y * av fun v => av fun t =>
    NPair w y v * NPair w y t * (NPair w v t)^2

theorem nine_moment (w : I → J → ℝ) (hw : ∀ x v, 0 ≤ w x v) :
    (av (fun y => (NMass w y)^3))^3 ≤ NProb w := by
  let g := NMass w
  let F := NPair w
  let B (y : J) := av fun v => F y v * (g v)^2
  let D (x : I) := av fun v => w x v * (g v)^2
  let hh (s : I × I) (v : J) := w s.1 v * w s.2 v
  have g0 (v : J) : 0 ≤ g v := nn fun x => hw x v
  have eB (y : J) : B y ^ 2 ≤ av (fun v => av fun t => F y v * F y t * (F v t)^2) := by
    let C (s : I × I) := av fun v => F y v * hh s v
    have hH (v : J) : (av fun s => hh s v) = (g v)^2 := by
      rw [G12.Chrom.avAB]; change (av fun x => av fun z => w x v*w z v) = _
      rw [factor, sq]
      rfl
    have hH2 (v t : J) : (av fun s => hh s v * hh s t) = (F v t)^2 := by
      rw [G12.Chrom.avAB]
      change (av fun x => av fun z => (w x v*w z v)*(w x t*w z t)) = _
      rw [show (av fun x => av fun z => (w x v*w z v)*(w x t*w z t)) =
          av (fun x => av fun z => (w x v*w x t)*(w z v*w z t)) from cong fun x => cong fun z => by ring,
        factor,sq]
      rfl
    have hC : av C = B y := by
      unfold C B; rw [G12.Slice.comm]; apply cong; intro v; rw [left,hH]
    have hC2 : (av fun s => (C s)^2) = av (fun v => av fun t => F y v * F y t * (F v t)^2) := by
      let LL (s : I × I) (v t : J) := (F y v * hh s v) * (F y t * hh s t)
      rw [show (av fun s => C s ^ 2) = av (fun s => av fun v => av fun t => LL s v t) from
          cong fun s => by unfold C; rw [sq,← factor], G12.Slice.comm]
      apply cong; intro v
      rw [G12.Slice.comm]
      apply cong; intro t
      rw [← hH2, ← left]
      exact cong fun s => by unfold LL; ring
    have c := cs (fun _ : I × I => (1:ℝ)) C
    simpa only [one_mul,one_pow,const,hC,hC2] using c
  let M := av fun v => (g v)^3
  have M0 : 0 ≤ M := nn fun v => pow_nonneg (g0 v) _
  have jeq : (av fun y => (g y)^2 * B y) = av (fun x => (D x)^2) := by
    unfold B
    conv_lhs => simp only [← left]
    let U (x : I) (y v : J) := (w x y*(g y)^2)*(w x v*(g v)^2)
    have e (y v : J) : (g y)^2 * (F y v * (g v)^2) = av fun x => U x y v := by
      unfold F NPair
      rw [← right,← left]
      exact cong fun x => by unfold U; ring
    simp only [e]
    rw [show (av fun y => av fun v => av fun x => U x y v) =
        av (fun y => av fun x => av fun v => U x y v) from cong fun y => G12.Slice.comm _,
      G12.Slice.comm]
    apply cong; intro x
    unfold U D
    rw [factor,sq]
  have meq : av D = M := by
    unfold D M; rw [G12.Slice.comm]; apply cong; intro v
    rw [right]
    change g v * g v^2 = _
    ring
  have sb : M^2 ≤ av (fun y => g y^2 * B y) := by
    rw [jeq]
    simpa only [one_mul,one_pow,const,meq] using cs (fun _ : I => (1:ℝ)) D
  have h := (pow_le_pow_left₀ (sq_nonneg M) sb 2).trans (by simpa only [sq] using cs_mul g g B g0)
  have t : M^4 ≤ M * av (fun y => g y * B y^2) := by
    convert h using 1
    · ring
    · unfold M; simp only [pow_succ,pow_zero,one_mul]
      congr 1
      exact cong fun y => by ring

  change M^3 ≤ NProb w
  rcases M0.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 3≠0)]
    exact nn fun y => mul_nonneg (g0 y) (nn fun v => nn fun t =>
      mul_nonneg (mul_nonneg (nn fun x => mul_nonneg (hw ..) (hw ..))
        (nn fun x => mul_nonneg (hw ..) (hw ..))) (sq_nonneg _))
  · have m3 : M^3 ≤ av (fun y => g y * B y^2) := le_of_mul_le_mul_left (by
      convert t using 1; ring) he
    exact m3.trans (mono fun y => mul_le_mul_of_nonneg_left (eB y) (g0 y))

#print axioms nine_moment
end G12.RootBlock

