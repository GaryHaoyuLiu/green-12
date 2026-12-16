import G12.Common

/-!
Uniform finite expectations and conditional mixing for biregular kernels.
All results hold without an underlying group or equal side sizes.
-/
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.Slice
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def av (f : I → ℝ) : ℝ := univ.expect f
lemma cong {f g : I → ℝ} (h : ∀ i, f i = g i) : av f = av g := congrArg av (funext h)
lemma mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  expect_le_expect fun i _ => h i
lemma nn {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  expect_nonneg fun i _ => h i
lemma comm (f : I → J → ℝ) :
    (av fun i => av fun j => f i j) = av fun j => av fun i => f i j := expect_comm _ _ _
@[simp] lemma const (a : ℝ) : (av fun _ : I => a) = a := Fintype.expect_const _
lemma plus (f g : I → ℝ) : (av fun i => f i + g i) = av f + av g := expect_add_distrib _ _ _
lemma minus (f g : I → ℝ) : (av fun i => f i - g i) = av f - av g := expect_sub_distrib _ _ _
lemma left (c : ℝ) (f : I → ℝ) : (av fun i => c * f i) = c * av f := (mul_expect _ _ _).symm
lemma right (f : I → ℝ) (c : ℝ) : (av fun i => f i * c) = av f * c := (expect_mul _ _ _).symm
lemma factor (f : I → ℝ) (g : J → ℝ) :
    (av fun i => av fun j => f i * g j) = av f * av g := by simp only [left, right]
lemma absAv (f : I → ℝ) : |av f| ≤ av fun i => |f i| := by
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    simpa [av, expect_neg_distrib] using mono (fun i => neg_le_abs (f i))
  · exact mono fun i => le_abs_self _
lemma cs (f g : I → ℝ) : (av fun i => f i * g i)^2 ≤ (av fun i => f i^2) * av fun i => g i^2 := by
  simp only [av, Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, sq (Fintype.card I : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
lemma young {u d m t : ℝ} (hu : u^2 ≤ d * m) (hd : 0 ≤ d) (hm : 0 ≤ m) (ht : 0 < t) :
    u ≤ (d * t⁻¹ + t * m) * (1 / 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  field_simp
  nlinarith [sq_nonneg (d - m * t^2), mul_le_mul_of_nonneg_right hu (sq_nonneg t)]

structure Kernel (I J : Type) [Fintype I] [Fintype J] where
  w : I → J → ℝ
  pos : ∀ i j, 0 ≤ w i j
  rows : ∀ i, (av fun j => w i j) = 1
  cols : ∀ j, (av fun i => w i j) = 1

namespace Kernel
variable (W : Kernel I J)

def g (u v : J) := av fun a => W.w a u * W.w a v
def pair (a b : I) := av fun u => W.w a u * W.w b u
def Q (e b a : I) := av fun u => W.w e u * (W.w b u * W.w a u)
def P (u : J) (h : I → ℝ) := av fun a => W.w a u * h a
def localErr (b : I) :=
  av fun u => av fun v => W.w b u * W.w b v * |W.g u v - 1|
def err := av fun u => av fun v => W.g u v * |W.g u v - 1|
def en := av fun e => av fun a => (W.pair e a - 1)^2
def moment := av fun e => av fun a => av fun b => W.Q e b a ^ 2
lemma Qpos (e b a : I) : 0 ≤ W.Q e b a :=
  nn fun _ => mul_nonneg (W.pos ..) (mul_nonneg (W.pos ..) (W.pos ..))
lemma Ppos (u : J) {h : I → ℝ} (hh : ∀ i, 0 ≤ h i) : 0 ≤ W.P u h :=
  nn fun a => mul_nonneg (W.pos ..) (hh a)
lemma pairPos (e a : I) : 0 ≤ W.pair e a := nn fun _ => mul_nonneg (W.pos ..) (W.pos ..)
lemma err_eq : (av fun b => W.localErr b) = W.err := by
  unfold localErr err g
  rw [comm]
  exact cong fun u => by rw [comm]; simp only [right]
lemma center (u v : J) :
    (av fun a => (W.w a u - 1) * (W.w a v - 1)) = W.g u v - 1 := by
  simp only [mul_sub, sub_mul, minus, one_mul, mul_one, const, W.cols, g]
  ring
lemma variance (b : I) (s : J → ℝ) (hs : ∀ u, |s u| ≤ 1) :
    (av fun a => (av fun u => W.w b u * s u * (W.w a u - 1))^2) ≤ W.localErr b := by
  calc
    _ = av fun a => av fun u => av fun v =>
        (W.w b u * W.w b v * (s u * s v)) * ((W.w a u - 1) * (W.w a v - 1)) := by
      apply cong; intro a
      rw [sq, ← factor]
      exact cong fun u => cong fun v => by ring
    _ ≤ _ := by
      rw [comm]
      apply mono; intro u
      rw [comm]
      apply mono; intro v
      rw [left, W.center, mul_assoc (W.w b u * _)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (W.pos ..) (W.pos ..))
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hs _) (abs_nonneg _) (hs _))

lemma mix_sq (b : I) (h : I → ℝ) :
    (av fun u => W.w b u * |W.P u h - av h|)^2 ≤ W.localErr b * (av fun a => h a ^ 2) := by
  let s : J → ℝ := fun u => if W.P u h - av h < 0 then -1 else 1
  have hs : ∀ u, |s u| ≤ 1 := fun u => by unfold s; split <;> simp
  let D : I → ℝ := fun a => av fun u => W.w b u * s u * (W.w a u - 1)
  have heq : (av fun u => W.w b u * |W.P u h - av h|) = av fun a => D a * h a := by
    conv_rhs => simp only [D, ← right]
    conv_rhs => rw [comm]
    apply cong; intro u
    rw [show |W.P u h - av h| = s u * (W.P u h - av h) by
      unfold s; split
      · rw [abs_of_neg (by assumption), neg_one_mul]
      · rw [abs_of_nonneg (by linarith), one_mul]]
    rw [← mul_assoc, P, ← minus, ← left]
    exact cong fun a => by ring
  rw [heq]
  exact (cs D h).trans (mul_le_mul_of_nonneg_right (W.variance b s hs) (nn fun _ => sq_nonneg _))

lemma mix (b : I) (h : I → ℝ) {t : ℝ} (ht : 0 < t) :
    (av fun u => W.w b u * |W.P u h - av h|) ≤
      (W.localErr b * t⁻¹ + t * (av fun a => h a ^ 2)) * (1 / 2) :=
  young (W.mix_sq b h) (nn fun _ => nn fun _ =>
    mul_nonneg (mul_nonneg (W.pos ..) (W.pos ..)) (abs_nonneg _)) (nn fun _ => sq_nonneg _) ht

lemma Qmean (e a : I) : (av fun b => W.Q e b a) = W.pair e a := by
  unfold Q pair
  rw [comm]; simp only [left, right, W.cols, one_mul]
lemma pairMean (e : I) : (av fun a => W.pair e a) = 1 := by
  unfold pair
  rw [comm]; simp only [left, W.cols, mul_one, W.rows]

lemma sliceMix (e : I) (h : I → ℝ) {t : ℝ} (ht : 0 < t) :
    (av fun d => |(av fun a => W.Q e d a * h a) - W.pair e d * av h|) ≤
      (W.localErr e * t⁻¹ + t * (av fun a => h a ^ 2)) * (1 / 2) := by
  refine le_trans ?_ (W.mix e h ht)
  calc
    _ ≤ av fun d => av fun u => W.w e u * W.w d u * |W.P u h - av h| := by
      apply mono; intro d
      have heq : (av fun a => W.Q e d a * h a) - W.pair e d * av h =
          av fun u => W.w e u * W.w d u * (W.P u h - av h) := by
        unfold Q pair P
        conv_lhs =>
          simp only [← right]
          rw [comm, ← minus]
        apply cong; intro u
        rw [mul_sub, ← left _ (fun a => W.w a u * h a)]
        apply congrArg (· - W.w e u * W.w d u * av h)
        apply cong; intro a; ring
      rw [heq]
      refine (absAv _).trans ?_
      apply mono; intro u
      rw [abs_mul, abs_of_nonneg (mul_nonneg (W.pos ..) (W.pos ..))]
    _ = _ := by rw [comm]; simp only [right, left, W.cols, mul_one]

end Kernel
end G12.Slice

