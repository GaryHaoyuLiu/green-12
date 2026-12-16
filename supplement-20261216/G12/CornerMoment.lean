import G12.Corner

noncomputable section
namespace G12.Rect
open Finset Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] (W : n → n → ℝ)

theorem two_interp {ι : Type*} [Fintype ι] (p f : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, p i * f i)^6 ≤ (∑ i, p i * √(f i))^4 * (∑ i, p i * (f i)^2)^2 := by
  let x i := p i * f i
  let u i := p i * √(f i)
  let v i := p i * (f i)^2
  let y i := p i * f i * √(f i)
  have hx : ∀ i, 0 ≤ x i := fun i => mul_nonneg (hp i) (hf i)
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg (hp i) (sq_nonneg _)
  have h1 : (∑ i, x i)^2 ≤ (∑ i, u i) * (∑ i, y i) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => mul_nonneg (hp i) (Real.sqrt_nonneg _)
    · exact fun i _ => mul_nonneg (hx i) (Real.sqrt_nonneg _)
    · intro i _
      dsimp only [x,u,y]
      linear_combination -(p i)^2 * f i * Real.sq_sqrt (hf i)
  have h2 : (∑ i, y i)^2 ≤ (∑ i, x i) * (∑ i, v i) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hx i) (fun i _ => hv i)
    intro i _
    apply le_of_eq
    dsimp only [x,v,y]
    rw [mul_pow,Real.sq_sqrt (hf i)]
    ring
  have h3 : (∑ i, x i)^3 ≤ (∑ i, u i)^2 * (∑ i, v i) := by
    rcases (sum_nonneg (s:=univ) fun i _ => hx i).eq_or_lt with he|hl
    · rw [← he,zero_pow (by decide : 3 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => hv i)
    apply le_of_mul_le_mul_left _ hl
    calc
      _ = ((∑ i, x i)^2)^2 := by ring
      _ ≤ ((∑ i, u i) * (∑ i, y i))^2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
      _ ≤ _ := by
        rw [mul_pow]
        linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (∑ i, u i))]
  have h4 := pow_le_pow_left₀ (pow_nonneg (sum_nonneg fun i _ => hx i) _) h3 2
  rw [mul_pow, ← pow_mul,← pow_mul] at h4
  exact h4

lemma two_first :
    (∑ i, ∑ j, mass W i * mass W j * path2 W i j) =
    ∑ i, mass W i * (deg W i)^2 := by
  simp only [path2,deg,sq,mul_sum,sum_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => by unfold kern; ring

def affinity := ∑ i, mass W i * (∑ j, mass W j * √(path2 W i j))

variable [Nonempty n] [DecidableEq n]
theorem affinity_bound (hw : ∀ a b, 0 ≤ W a b) (hm : ∑ i, mass W i = 1) :
    (affinity W)^4 ≤ (op W ^5).trace := by
  let f i := ∑ j, mass W j * √(path2 W i j)
  have h1 := cauchyMean (mass W) f (mass_nonneg W hw) hm
  have h2 := cauchyMean (mass W) (fun i => (f i)^2) (mass_nonneg W hw) hm
  unfold affinity
  rw [show 4=2*2 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans (h2.trans ?_)
  simp only [←pow_mul]
  exact sum_le_sum fun i _ => root_five W hw i

theorem fourth_fifth (hw : ∀ a b, 0 ≤ W a b) (hm : ∑ i, mass W i = 1) :
    (∑ i, mass W i * (deg W i)^2)^6 ≤ (op W ^5).trace * ((op W ^4).trace)^2 := by
  have h := two_interp
    (fun i : (n×n) × (n×n) => mass W i.1 * mass W i.2)
    (fun i => path2 W i.1 i.2)
    (fun i => mul_nonneg (mass_nonneg W hw _) (mass_nonneg W hw _))
    (fun i => path2_nn W hw _ _)
  simp only [Fintype.sum_prod_type (α₁:=n×n) (α₂:=n×n)] at h
  rw [two_first,
      ← path2_four W hw] at h
  have hu : (∑ i, ∑ j, mass W i * mass W j * √(path2 W i j)) = affinity W := by
    simp only [affinity,mul_assoc,mul_sum]
  rw [hu] at h
  exact h.trans (mul_le_mul_of_nonneg_right (affinity_bound W hw hm) (sq_nonneg _))

theorem first_fourth_fifth (hw : ∀ a b, 0 ≤ W a b) (hm : ∑ i, mass W i = 1) :
    (∑ i, mass W i * deg W i)^12 ≤ (op W ^5).trace * ((op W ^4).trace)^2 := by
  rw [show 12=2*6 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (cauchyMean _ _ (mass_nonneg W hw) hm) 6).trans
    (fourth_fifth W hw hm)

#print axioms affinity_bound
#print axioms fourth_fifth
#print axioms first_fourth_fifth
end G12.Rect

