import RadialK33
namespace G12.Radial
open Finset Module
open scoped Classical NNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A]
def L (f : A → ℝ≥0) : ℝ≥0 := (∑ a, f a ^3) ^ ((3:ℝ)⁻¹)
lemma Lcube (f : A → ℝ≥0) : L f ^3 = ∑ a, f a ^3 := by
  unfold L
  simpa only [Nat.cast_ofNat] using NNReal.rpow_inv_natCast_pow (∑ a, f a ^3) (n:=3) (by decide)

lemma holder3 (f g h : A → ℝ≥0) :
    ∑ a, f a * g a * h a ≤ L f * L g * L h := by
  have h1 := NNReal.inner_le_Lp_mul_Lq univ (fun a => f a * g a) h
    (show Real.HolderConjugate (3/2) 3 by rw [Real.holderConjugate_iff]; norm_num)
  have h2 := NNReal.inner_le_Lp_mul_Lq univ (fun a => (f a)^((3:ℝ)/2))
    (fun a => (g a)^((3:ℝ)/2))
    (show Real.HolderConjugate 2 2 by rw [Real.holderConjugate_iff]; norm_num)
  have aux (x : ℝ≥0) : (x^((3:ℝ)/2))^(2:ℝ) = x^3 := by
    rw [←NNReal.rpow_mul,show ((3:ℝ)/2)*2=(↑(3:ℕ):ℝ) by norm_num, NNReal.rpow_natCast]
  have aux' (x : ℝ≥0) : x^(3:ℝ) = x^3 := by
    rw [show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,NNReal.rpow_natCast]
  simp only [aux] at h2
  simp only [NNReal.mul_rpow,aux',one_div] at h1
  apply h1.trans
  apply mul_le_mul_left
  apply (NNReal.rpow_le_rpow h2 (show 0≤((3:ℝ)/2)⁻¹ by norm_num)).trans
  unfold L
  rw [NNReal.mul_rpow,←NNReal.rpow_mul,←NNReal.rpow_mul,
    show 1/(2:ℝ) * (3/2)⁻¹ = (3:ℝ)⁻¹ by norm_num]

lemma holder5 (s : A → ℝ≥0) (f g h : A → ℝ≥0) (r a b : ℝ≥0)
    (hs : ∀ x, s x = a * b * (f x * g x * h x))
    (hr : r = a * b * (L f * L g * L h)) : ∑ x, s x ≤ r := by
  simp_rw [hs,hr,←mul_sum]
  exact mul_le_mul_right (holder3 f g h) _

def L2 (f : A → A → ℝ≥0) : ℝ≥0 := L (fun a => L (f a))
def L3 (f : A → A → A → ℝ≥0) : ℝ≥0 := L (fun a => L2 (f a))

lemma L3_cube (f : A → A → A → ℝ≥0) : L3 f ^3 = ∑ a, ∑ b, ∑ c, f a b c^3 := by
  simp only [L3,L2,Lcube]

lemma finner (f g h i j : A → A → A → ℝ≥0) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c * g b c d * h c d e * i a d e * j a b e ≤ L3 f * L3 g * L3 h * L3 i * L3 j := by
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c * g b c d * h c d e * i a d e * j a b e ≤ ∑ a, ∑ b, ∑ c, ∑ d, f a b c * g b c d * L (h c d) * L (i a d) * L (j a b) := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro b _
      apply sum_le_sum; intro c _
      apply sum_le_sum; intro d _
      apply holder5 _ (h c d) (i a d) (j a b) _ (f a b c) (g b c d)
      · intro e; ac_rfl
      · ac_rfl
    _ ≤ ∑ a, ∑ b, ∑ c, f a b c * L (g b c) * L2 (h c) * L2 (i a) * L (j a b) := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro b _
      apply sum_le_sum; intro c _
      apply holder5 _ (g b c) (fun x => L (h c x)) (fun x => L (i a x)) _ (f a b c) (L (j a b))
      · intro d; ac_rfl
      · simp only [L2]; ac_rfl
    _ ≤ ∑ a, ∑ b, L (f a b) * L2 (g b) * L3 h * L2 (i a) * L (j a b) := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro b _
      apply holder5 _ (f a b) (fun x => L (g b x)) (fun x => L2 (h x)) _ (L2 (i a)) (L (j a b))
      · intro c; ac_rfl
      · simp only [L3,L2]; ac_rfl
    _ ≤ ∑ a, L2 (f a) * L3 g * L3 h * L2 (i a) * L2 (j a) := by
      apply sum_le_sum; intro a _
      apply holder5 _ (fun x => L (f a x)) (fun x => L2 (g x)) (fun x => L (j a x)) _ (L3 h) (L2 (i a))
      · intro b; ac_rfl
      · simp only [L3,L2]; ac_rfl
    _ ≤ L3 f * L3 g * L3 h * L3 i * L3 j := by
      apply holder5 _ (fun x => L2 (f x)) (fun x => L2 (i x)) (fun x => L2 (j x)) _ (L3 g) (L3 h)
      · intro a; ac_rfl
      · simp only [L3,L2]; ac_rfl

variable {K : Type} [Field K] [Fintype K] [NeZero (2:K)]

def trip (A : Type) : (Fin 3 → A) ≃ A × A × A where
  toFun f := (f 0,f 1,f 2)
  invFun v := ![v.1,v.2.1,v.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv v := rfl

lemma tri_sum (f : (Fin 3 → A) → ℕ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, f ![a,b,c] := by
  rw [← Equiv.sum_comp (trip A).symm]
  simp only [Fintype.sum_prod_type]
  rfl

def wt (r : Fin 3 → K) (x y z : V K) := #(star ![x,y,z] r)
lemma wt_L (r : Fin 3 → K) :
    L3 (fun x y z => (wt r x y z : ℝ≥0)) ≤ 5 * (q K : ℝ≥0)^3 := by
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [L3_cube]
  have e := third r
  rw [tri_sum] at e
  have aux : ∑ a, ∑ b, ∑ c, (wt r a b c)^3 ≤ (5 * (q K)^3)^3 := by
    refine e.trans ?_
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  exact_mod_cast aux

lemma wt_finner (r s t u v : Fin 3 → K) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, wt r a b c * wt s b c d * wt t c d e *
      wt u a d e * wt v a b e) ≤ 3125 * q K ^ 15 := by
  have h := finner (fun a b c => (wt r a b c : ℝ≥0)) (fun a b c => (wt s a b c : ℝ≥0))
    (fun a b c => (wt t a b c : ℝ≥0)) (fun a b c => (wt u a b c : ℝ≥0))
    (fun a b c => (wt v a b c : ℝ≥0))
  have b := h.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (wt_L r) (wt_L s))
    (wt_L t)) (wt_L u)) (wt_L v))
  have e : (5 * (q K : ℝ≥0)^3) * (5 * (q K : ℝ≥0)^3) * (5 * (q K : ℝ≥0)^3) *
      (5 * (q K : ℝ≥0)^3) * (5 * (q K : ℝ≥0)^3) = 3125 * (q K : ℝ≥0)^15 := by ring
  rw [e] at b
  exact_mod_cast b

#print axioms wt_finner

end
end G12.Radial
