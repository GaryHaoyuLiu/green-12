import G12.TraceMix
import G12.Deficit
import G12.Pairs

/- Projection gain on unordered frequency pairs. -/
noncomputable section
namespace G12.Projection
open Finset G12.TraceMix G12.Deficit
open scoped BigOperators ComplexConjugate ComplexOrder
variable {ι : Type} [Fintype ι] [LinearOrder ι]

open G12.Finite


omit [LinearOrder ι] in
lemma variance_real (w a : ι → ℝ) :
    (∑ i, ∑ j, w i * w j * (a i - a j)^2) =
      2 * ((∑ i, w i) * (∑ i, w i * a i^2) - (∑ i, w i * a i)^2) := by
  calc
    _ = ∑ i, ∑ j, ((w i * a i^2) * w j + w i * (w j * a j^2) -
      2 * ((w i * a i) * (w j * a j))) := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring

theorem pairVariance (w : ι → ℝ) (a : ι → ℂ) :
    ∑ e : E ι, w e.1.1 * w e.1.2 * ‖a e.1.1 - a e.1.2‖^2 ≤
    (∑ i, w i) * ∑ i, w i * ‖a i‖^2 := by
  have h : (∑ i, ∑ j, w i * w j * ‖a i - a j‖^2) =
      2 * (∑ e : E ι, w e.1.1 * w e.1.2 * ‖a e.1.1 - a e.1.2‖^2) := by
    rw [sum_ordered]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sum_const_zero, zero_add, mul_sum]
    apply sum_congr rfl
    intro e _
    rw [norm_sub_rev (a e.1.2)]
    ring
  have hsq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have g : (∑ i, ∑ j, w i * w j * ‖a i - a j‖^2) ≤
      2 * ((∑ i, w i) * ∑ i, w i * ‖a i‖^2) := by
    simp only [hsq, Complex.sub_re, Complex.sub_im, mul_add, sum_add_distrib]
    have e := variance_real w (fun i => (a i).re)
    have f := variance_real w (fun i => (a i).im)
    linarith only [e,f,sq_nonneg (∑ i, w i * (a i).re),sq_nonneg (∑ i, w i * (a i).im)]
  linarith only [h,g]

variable [AddCommGroup ι]

def diff (F α : ι → ℂ) (i j k : ι) := conj (α i) * F (i-k) - conj (α j) * F (j-k)

omit [Fintype ι] [LinearOrder ι] in
lemma diff_norm (F α : ι → ℂ) (hF : ∀ i, F (-i) = conj (F i)) (hα : ∀ i, ‖α i‖ = 1)
    (i j k l : ι) (h : i+j=k+l) : ‖diff F α i j k‖ = ‖diff F α i j l‖ := by
  have hu (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have e : conj (α i) * conj (α j) * conj (diff F α i j l) = -diff F α i j k := by
    unfold diff
    rw [show i-l=-(j-k) by rw [neg_sub]; exact sub_eq_sub_iff_add_eq_add.mpr h,
        show j-l=-(i-k) by rw [neg_sub]; exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans h), hF, hF]
    simp only [map_sub, map_mul, starRingEnd_self_apply]
    have i' := hu _ (hα i)
    have j' := hu _ (hα j)
    grind
  have ne := congrArg norm e
  simpa only [norm_mul, hα, one_mul, Complex.norm_conj, norm_neg] using ne.symm
#print axioms pairVariance
#print axioms diff_norm

omit [Fintype ι] in
lemma entry_le (u : ι → ℝ) (F α : ι → ℂ) (hu : ∀ i, 0 ≤ u i)
    (hF : ∀ i, F (-i) = conj (F i)) (hα : ∀ i, ‖α i‖ = 1)
    (i j k l : ι) (h : i+j=k+l) :
    (u i * u j)^3 * ‖entry u F α i j k l‖^2 ≤
      (u i * u j)^4 * ((u k)^2 * ‖diff F α i j k‖^2 + (u l)^2 * ‖diff F α i j l‖^2) / 2 := by
  have n : ‖(α k * diff F α i j k - α l * diff F α i j l) / 2‖ ≤ ‖diff F α i j k‖ := by
    rw [norm_div, show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    have h₁ := norm_sub_le (α k * diff F α i j k) (α l * diff F α i j l)
    rw [norm_mul, norm_mul, hα, hα, one_mul, one_mul, ← diff_norm F α hF hα _ _ _ _ h] at h₁
    linarith
  unfold entry
  rw [if_pos h, norm_mul, norm_mul, mul_pow _ _ 2, mul_pow _ _ 2, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (hu _) (hu _)), Real.sq_sqrt (mul_nonneg (hu _) (hu _)),
    ← diff_norm F α hF hα _ _ _ _ h]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) n 2) (mul_nonneg (mul_nonneg (hu _) (hu _))
      (mul_nonneg (hu _) (hu _)))) (pow_nonneg (mul_nonneg (hu _) (hu _)) 3))
  nlinarith only [mul_nonneg (show 0 ≤ (u i * u j)^4 * ‖diff F α i j k‖^2 by positivity)
    (sq_nonneg (u k - u l))]

lemma sum_by_momentum (s : ι) (g : ι → ℝ) (hg : ∀ k, 0 ≤ g k) :
    (∑ e : E ι, if s=e.1.1+e.1.2 then g e.1.1 + g e.1.2 else 0) ≤ ∑ k, g k := by
  have hs : (∑ k, ∑ l, if s=k+l then g k else 0) = ∑ k, g k := by
    apply sum_congr rfl
    intro k _
    simp_rw [← sub_eq_iff_eq_add', Fintype.sum_ite_eq]
  rw [← hs, sum_ordered]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun i _ => by split <;> simp [hg]
  apply sum_le_sum
  intro e _
  rw [add_comm e.1.2 e.1.1]
  split <;> simp_all
#print axioms entry_le
#print axioms sum_by_momentum

lemma rowBound (u : ι → ℝ) (F α : ι → ℂ) (hu : ∀ i, 0 ≤ u i)
    (hF : ∀ i, F (-i) = conj (F i)) (hα : ∀ i, ‖α i‖ = 1) (i j : ι) :
    (∑ e : E ι, (u i * u j)^3 * ‖entry u F α i j e.1.1 e.1.2‖^2) ≤
      ∑ k, u k^2 / 2 * (u i^4 * u j^4 * ‖diff F α i j k‖^2) := by
  apply le_trans _ (sum_by_momentum (i+j)
    (fun k => u k^2 / 2 * (u i^4 * u j^4 * ‖diff F α i j k‖^2)) (fun k => by positivity))
  apply sum_le_sum
  intro e _
  by_cases h : i+j=e.1.1+e.1.2
  · rw [if_pos h]
    apply le_trans (entry_le u F α hu hF hα i j e.1.1 e.1.2 h)
    apply le_of_eq
    ring
  · simp [entry,h]

theorem gain (u : ι → ℝ) (F α : ι → ℂ) (hm : ∀ i, ‖F i‖ = u i)
    (hF : ∀ i, F (-i) = conj (F i)) (hα : ∀ i, ‖α i‖ = 1) :
    (∑ e : E ι, ∑ e' : E ι, d u e ^ 3 * ‖R u F α e e'‖^2)
       ≤ (X u ^ 3 - X u * deficit u) / 2 := by
  have hu : ∀ i, 0 ≤ u i := fun i => (hm i) ▸ norm_nonneg _
  have he (i : ι) : u (-i) = u i := by rw [← hm, hF, Complex.norm_conj, hm]
  apply le_trans (sum_le_sum (s := univ) (fun (e : E ι) _ =>
    rowBound u F α hu hF hα e.1.1 e.1.2))
  rw [sum_comm]
  calc
    _ ≤ ∑ k, u k^2 / 2 * (X u * ∑ i, u i^4 * u (i-k)^2) := by
      apply sum_le_sum
      intro k _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have H := pairVariance (fun i => u i ^ 4) (fun i => conj (α i) * F (i-k))
      simp only [norm_mul, Complex.norm_conj, hα, one_mul, hm] at H
      exact H
    _ = X u / 2 * (∑ i, u i^4 * P u i) := by
      unfold P
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      have eh : u (k-i) = u (i-k) := by rw [← neg_sub, he]
      rw [eh]
      ring
    _ = _ := by rw [deficit_expand]; ring
#print axioms gain

omit [LinearOrder ι] [AddCommGroup ι] in
lemma X_le (u : ι → ℝ) (i : ι) : u i ^ 4 ≤ X u :=
  single_le_sum (f:=fun j => u j ^4) (fun j _ => by positivity) (mem_univ i)

omit [AddCommGroup ι] in
lemma weight_bound (u : ι → ℝ) :
    2 * (∑ e : E ι, d u e ^ 5) ≤ ∑ i, (u i ^ 6 * (X u - u i ^ 4)) := by
  have e : (∑ i, u i ^ 6 * (X u - u i ^ 4)) =
      ∑ p : E ι, (u p.1.1 ^ 6 * u p.1.2 ^ 4 + u p.1.2 ^ 6 * u p.1.1 ^ 4) := by
    simp only [mul_sub, sum_sub_distrib]
    unfold X
    simp_rw [mul_sum]
    rw [sum_ordered (fun i j => u i ^6 * u j ^4)]
    ring
  rw [e, mul_sum]
  apply sum_le_sum
  intro p _
  unfold d
  nlinarith only [mul_nonneg (show 0 ≤ u p.1.1 ^4 * u p.1.2 ^4 by positivity)
    (sq_nonneg (u p.1.1 - u p.1.2))]

omit [LinearOrder ι] [AddCommGroup ι] in
lemma weight_sq (u : ι → ℝ) :
    27 * (∑ i, u i ^ 6 * (X u - u i ^ 4))^2 ≤ 4 * X u ^ 5 := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun i => u i ^2)
    (fun i => u i ^4 * (X u - u i^4))
  have g : (∑ i, u i ^ 6 * (X u - u i ^ 4))^2 ≤
      X u * ∑ i, u i ^ 8 * (X u - u i ^ 4)^2 := by
    simp_rw [← mul_assoc, ← pow_add, mul_pow, ← pow_mul] at c
    exact c
  have f : 27 * (∑ i, u i ^ 8 * (X u - u i ^ 4)^2) ≤ ∑ i, u i^4 * (4 * X u ^ 3) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have e : u i^4 ≤ X u := single_le_sum (f:=fun j => u j ^4)
      (fun j _ => by positivity) (mem_univ i)
    have t : 0 ≤ 4 * X u - 3 * u i ^4 := by linarith [X_nonneg u]
    nlinarith only [mul_nonneg (show 0 ≤ u i^4 by positivity)
      (mul_nonneg (sq_nonneg (X u - 3 * u i^4)) t)]
  rw [← sum_mul] at f
  have h := mul_le_mul_of_nonneg_left f (X_nonneg u)
  unfold X at *
  linarith only [g,h]

omit [AddCommGroup ι] in
theorem diag_bound (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ tr (diagR (d u)^5) ∧ 27 * tr (diagR (d u)^5)^2 ≤ X u^5 := by
  have h : tr (diagR (d u)^5) = ∑ e : E ι, d u e ^ 5 := by
    unfold tr diagR
    rw [Matrix.diagonal_pow, Matrix.trace, Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, Matrix.diagonal_apply_eq, Pi.pow_apply, ← Complex.ofReal_pow,
        Complex.ofReal_re]
  rw [h]
  have k : 0 ≤ ∑ e : E ι, d u e ^ 5 :=
    sum_nonneg fun e _ => pow_nonneg (mul_nonneg (hu _) (hu _)) _
  refine ⟨k,?_⟩
  have a := pow_le_pow_left₀ (by positivity) (weight_bound u) 2
  linarith only [a, weight_sq u]
#print axioms diag_bound

omit [Fintype ι] in
lemma entry_diag (u : ι → ℝ) (F α : ι → ℂ) (hm : ∀ i, ‖F i‖ = u i)
    (hz : F 0 = 0) (hα : ∀ i, ‖α i‖ = 1)
    (t : ℝ) (ht : ∀ i, u i ≤ t) (i j : ι) :
    (entry u F α i j i j).re ≤ t * (u i * u j) := by
  have hu : ∀ i, 0 ≤ u i := fun i => (hm i) ▸ norm_nonneg _
  apply le_trans (Complex.re_le_norm _)
  simp only [entry, if_true, sub_self, hz, mul_zero, zero_sub, sub_zero, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← sq, norm_pow, Real.sq_sqrt (mul_nonneg (hu _) (hu _))]
  rw [mul_comm t]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hu _) (hu _))
  rw [norm_div,show ‖(2:ℂ)‖ = (2 : ℝ) by norm_num]
  apply le_trans (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num))
  simp only [norm_mul, norm_neg, Complex.norm_conj, hα, one_mul, hm]
  linarith [ht (i-j), ht (j-i)]

theorem upper (u : ι → ℝ) (F α : ι → ℂ) (hm : ∀ i, ‖F i‖ = u i)
    (hz : F 0 = 0) (hF : ∀ i, F (-i) = conj (F i)) (hα : ∀ i, ‖α i‖ = 1)
    (t k : ℝ) (ht : ∀ i, u i ≤ t) (hk : 0 ≤ k)
    (hl : (k • diagR (d u) + R u F α).PosSemidef)
    (hu : (k • diagR (d u) - R u F α).PosSemidef) :
    tr ((diagR (d u) + R u F α)^5) ≤ (1 + 5*t) * tr (diagR (d u)^5) +
    (10+10*k+5*k^2+k^3) * ((X u^3 - X u * deficit u)/2) := by
  have hpos : ∀ i, 0 ≤ u i := fun i => (hm i) ▸ norm_nonneg _
  have hR : (R u F α).IsHermitian := by
    have e := hl.isHermitian.sub hu.isHermitian
    unfold Matrix.IsHermitian at e ⊢
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_sub] at e
    ext i j
    have h := congrFun (congrFun e i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at h
    grind
  apply le_trans (TraceMix.upper _ _ t k hk (fun e => mul_nonneg (hpos _) (hpos _))
    hR (fun e => entry_diag u F α hm hz hα t ht e.1.1 e.1.2) hl hu)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [diagonal_moment _ _ hR]
  exact gain u F α hm hF hα

theorem small (u : ι → ℝ) (F α : ι → ℂ) (hm : ∀ i, ‖F i‖ = u i)
    (hz : F 0 = 0) (hF : ∀ i, F (-i) = conj (F i)) (hα : ∀ i, ‖α i‖ = 1)
    (hx : X u ≤ 21/200)
    (hl : ((6:ℝ) • diagR (d u) + R u F α).PosSemidef)
    (hu : ((6:ℝ) • diagR (d u) - R u F α).PosSemidef) :
    tr ((diagR (d u) + R u F α)^5) ≤ 77/20 * tr (diagR (d u)^5) +
    233 * (X u^3 - X u * deficit u) := by
  have ht (i : ι) : u i ≤ 57/100 := by
    by_contra! H
    have c := pow_lt_pow_left₀ H (by norm_num) (show 4 ≠ 0 by decide)
    linarith only [c,hx,X_le u i]
  have e := upper u F α hm hz hF hα (57/100) 6 ht (by norm_num) hl hu
  linarith only [e]
#print axioms upper
#print axioms small
end G12.Projection

