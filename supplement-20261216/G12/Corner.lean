import G12.Rect

/- Swap the two column corners of a rectangle before Cauchy. -/
noncomputable section
namespace G12.Rect
open Finset Matrix
variable {n : Type*} [Fintype n] (W : n → n → ℝ)
set_option linter.unusedSectionVars false

theorem corner_exchange (hw : ∀ a b, 0 ≤ W a b) (v : n × n → ℝ) :
    box W (fun i j => v i * v j * (v (sw i j) * v (sw j i))) ≤
    box W (fun i j => (v i)^2 * (v j)^2) := by
  let ψ := fun i j => (v i)^2 * (v j)^2
  have hs : 2 * box W (fun i j => v i * v j * (v (sw i j) * v (sw j i))) ≤
      box W ψ + box W (fun i j => ψ (sw i j) (sw j i)) := by
    rw [← box_const,← box_add]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by
        dsimp only [ψ]
        nlinarith only [sq_nonneg (v i*v j-v (sw i j)*v (sw j i))]) (vol_nonneg W hw i j)
  rw [switch] at hs
  dsimp only [ψ] at hs
  linarith only [hs]

theorem corner_box [Nonempty n] (hw : ∀ a b, 0 ≤ W a b) (v : n × n → ℝ) :
    (∑ i, mass W i * v i)^4 ≤ box W (fun i j => (v i)^2 * (v j)^2) := by
  let p := fun _ : n => (Fintype.card n : ℝ)⁻¹
  have hp : ∀ i, 0 ≤ p i := fun _ => by dsimp [p]; positivity
  have h1 : ∑ i, p i = 1 := by
    have hn : (Fintype.card n : ℝ) ≠ 0 := by positivity
    simp [p,hn]
  let Y := fun a b => W a b * v (a,b)
  have h := c4 Y p p hp hp h1 h1
  have he : (∑ i, mass W i * v i) = ∑ a, ∑ b, p a * p b * Y a b := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      simp only [mass,p,Y,div_eq_mul_inv]
      ring
  rw [he]
  refine h.trans (le_trans (le_of_eq ?_) (corner_exchange W hw v))
  simp only [box,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => by
      simp only [vol,mass,kern,sw,p,Y,div_eq_mul_inv]
      ring

def path2 (i j : n × n) := ∑ k, mass W k * kern W i k * kern W k j

lemma path2_nn (hw : ∀ a b, 0 ≤ W a b) (i j : n × n) : 0 ≤ path2 W i j :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mass_nonneg W hw _)
    (kern_nonneg W hw _ _)) (kern_nonneg W hw _ _)

lemma path2_swap (i j : n × n) : path2 W j i = path2 W i j := by
  exact sum_congr rfl fun k _ => by unfold kern; ring

variable [DecidableEq n]
lemma path2_eq (hw : ∀ a b, 0 ≤ W a b) (i j : n × n) :
    (op W ^2) i j = √(mass W i) * √(mass W j) * path2 W i j := by
  rw [sq,Matrix.mul_apply,path2,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [op,of_apply]
  linear_combination (√(mass W i) * √(mass W j) * kern W i k * kern W k j) *
    Real.sq_sqrt (mass_nonneg W hw k)

lemma path2_four (hw : ∀ a b, 0 ≤ W a b) :
    (op W ^4).trace = ∑ i, ∑ j, mass W i * mass W j * (path2 W i j)^2 := by
  rw [show 4=2+2 by rfl, pow_add]
  simp only [trace,diag_apply,Matrix.mul_apply,path2_eq W hw]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [path2_swap W i j]
  calc
    _ = (√(mass W i))^2 * (√(mass W j))^2 * (path2 W i j)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (mass_nonneg W hw _), Real.sq_sqrt (mass_nonneg W hw _)]

lemma path2_five (hw : ∀ a b, 0 ≤ W a b) (i : n × n) :
    (op W^5) i i = mass W i * box W (fun j k => path2 W i j * path2 W i k) := by
  rw [show 5=2+3 by rfl,pow_add,pow_succ' _ 2,Matrix.mul_apply]
  simp only [box,Matrix.mul_apply,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [path2_eq W hw,path2_eq W hw,path2_swap W i k]
  simp only [op,of_apply,vol]
  calc
    _ = (√(mass W i))^2 * (√(mass W j))^2 * (√(mass W k))^2 *
        kern W j k * (path2 W i j * path2 W i k) := by ring
    _ = _ := by
      rw [Real.sq_sqrt (mass_nonneg W hw i), Real.sq_sqrt (mass_nonneg W hw j),
          Real.sq_sqrt (mass_nonneg W hw k)]
      ring

theorem root_five [Nonempty n] (hw : ∀ a b, 0 ≤ W a b) (i : n × n) :
    mass W i * (∑ j, mass W j * √(path2 W i j))^4 ≤ (op W ^5) i i := by
  rw [path2_five W hw]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg W hw i)
  have h := corner_box W hw (fun j => √(path2 W i j))
  simp only [Real.sq_sqrt (path2_nn W hw _ _)] at h
  exact h

#print axioms corner_box
#print axioms path2_four
#print axioms root_five
end G12.Rect

