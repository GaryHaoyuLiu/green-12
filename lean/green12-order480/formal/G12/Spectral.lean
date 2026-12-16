import G12.Common
open Matrix Unitary
open scoped ComplexOrder ComplexConjugate Matrix

/-! Finite-dimensional fifth moment comparison. -/
namespace G12.Spectral
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {T P : Matrix n n ℂ}

noncomputable def quad (T : Matrix n n ℂ) (v : n → ℂ) := (star v ⬝ᵥ T *ᵥ v).re

lemma rotate (U : unitary (Matrix n n ℂ)) (v : n → ℂ) (D : Matrix n n ℂ) :
    quad (conjStarAlgAut ℂ _ U D) v = quad D (star (U : Matrix n n ℂ) *ᵥ v) := by
  unfold quad
  rw [conjStarAlgAut_apply, star_mulVec, star_eq_conjTranspose,
    conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

lemma diag_eval (v : n → ℂ) (d : n → ℝ) :
    quad (diagonal (fun i => (d i : ℂ))) v = ∑ i, Complex.normSq (v i) * d i := by
  unfold quad dotProduct
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mulVec_diagonal, Complex.normSq_apply]
  ring

lemma unit_weights (U : unitary (Matrix n n ℂ)) (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∑ i, Complex.normSq ((star (U : Matrix n n ℂ) *ᵥ v) i) = 1 := by
  have h := rotate U v 1
  rw [map_one, show quad 1 v = 1 by simp [quad, hv]] at h
  have H := diag_eval (star (U : Matrix n n ℂ) *ᵥ v) (fun _ => 1)
  simpa [← h, diagonal_one] using H.symm

lemma herm_pow (hT : T.IsHermitian) (v : n → ℂ) (k : ℕ) :
    quad (T ^ k) v =
      ∑ i, Complex.normSq ((star (hT.eigenvectorUnitary : Matrix n n ℂ) *ᵥ v) i) *
          hT.eigenvalues i ^ k := by
  have h : T ^ k = conjStarAlgAut ℂ _ hT.eigenvectorUnitary
      (diagonal (fun i => ((hT.eigenvalues i ^ k : ℝ) : ℂ))) := by
    nth_rw 1 [hT.spectral_theorem]
    rw [← map_pow, diagonal_pow]
    congr 2
    funext i
    simp
  rw [h, rotate, diag_eval]

lemma tangent5 {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    5*a^4*x - 4*a^5 ≤ x^5 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-a)) 
    (show 0 ≤ x^3 + 2*a*x^2 + 3*a^2*x + 4*a^3 by positivity)]

omit [DecidableEq n] in
lemma jensen5 (a : ℝ) (ha : 0 ≤ a) (x w : n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hax : a ≤ ∑ i, w i * x i) :
    a^5 ≤ ∑ i, w i * (x i)^5 := by
  calc
    _ ≤ 5*a^4*(∑ i, w i * x i) - 4*a^5 * (∑ i, w i) := by
          rw [hw1]
          nlinarith only [mul_le_mul_of_nonneg_left hax (show 0 ≤ a^4 by positivity)]
    _ ≤ _ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_le_sum
          intro i _
          nlinarith only [mul_le_mul_of_nonneg_left (tangent5 ha (hx i)) (hw i)]

lemma psd_jensen5 (hP : P.PosSemidef) (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    quad P v ^ 5 ≤ quad (P^5) v := by
  have h0 : 0 ≤ quad P v := (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg v)).1
  rw [herm_pow hP.isHermitian]
  apply jensen5 _ h0 _ _ hP.eigenvalues_nonneg (fun _ => Complex.normSq_nonneg _)
    (unit_weights _ _ hv)
  simpa using le_of_eq (herm_pow hP.isHermitian v 1)


lemma col_unit (U : unitary (Matrix n n ℂ)) (i : n) :
    star ((U : Matrix n n ℂ).col i) ⬝ᵥ ((U : Matrix n n ℂ).col i) = 1 := by
  have h := congrArg (fun A : Matrix n n ℂ => A i i) U.property.1
  simpa [star_eq_conjTranspose, Matrix.mul_apply, dotProduct, Matrix.col] using h

lemma trace_quad (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    A.trace.re = ∑ i, quad A ((U : Matrix n n ℂ).col i) := by
  have h : (star (U : Matrix n n ℂ) * (A * (U : Matrix n n ℂ))).trace = A.trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, U.property.2, Matrix.one_mul]
  rw [← h, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [quad, Matrix.mul_apply, star_eq_conjTranspose, dotProduct, Matrix.col, Matrix.mulVec]

lemma diag_pow (hT : T.IsHermitian) (k : ℕ) (i : n) :
    quad (T^k) ((hT.eigenvectorUnitary : Matrix n n ℂ).col i) = hT.eigenvalues i ^ k := by
  have h := congrArg (fun A : Matrix n n ℂ => (A i i).re)
      (congrArg (fun A : Matrix n n ℂ => A ^ k) hT.conjStarAlgAut_star_eigenvectorUnitary)
  simp only [← map_pow, diagonal_pow, diagonal_apply_eq, Pi.pow_apply, Function.comp_apply] at h
  simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.mul_assoc] at h
  simpa [quad, Matrix.mul_apply, star_eq_conjTranspose, dotProduct, Matrix.col, Matrix.mulVec, ← Complex.ofReal_pow] using h

lemma ray_le [Nonempty n] (hT : T.IsHermitian) (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ i, quad T v ≤ hT.eigenvalues i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ hT.eigenvalues Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have h := herm_pow hT v 1
  simp only [pow_one] at h
  rw [h]
  refine le_trans (Finset.sum_le_sum (fun j hj =>
    mul_le_mul_of_nonneg_left (hi j hj) (Complex.normSq_nonneg _))) ?_
  rw [← Finset.sum_mul, unit_weights _ _ hv, one_mul]


lemma psd_single (hP : P.PosSemidef) (hTP : (T+P).PosSemidef)
    (w : n → ℂ) (hw : star w ⬝ᵥ w = 1) :
    0 ≤ (quad T w)^5 + quad (P^5) w := by
  have h : 0 ≤ quad (T+P) w := (Complex.nonneg_iff.mp (hTP.dotProduct_mulVec_nonneg w)).1
  have hadd : quad (T+P) w = quad T w + quad P w := by
    simp [quad, Matrix.add_mulVec, dotProduct_add]
  rw [hadd] at h
  have he : -quad T w ≤ quad P w := by linarith
  have hh := ((show Odd 5 from ⟨2, rfl⟩).strictMono_pow.monotone he).trans (psd_jensen5 hP w hw)
  nlinarith

/-- For Hermitian T and PSD majorant P for -T the fifth moment of P pays for
    every negative eigenvalue without using a top Rayleigh contribution. -/
theorem majorant [Nonempty n] (hT : T.IsHermitian) (hP : P.PosSemidef)
    (hTP : (T+P).PosSemidef) (v : n → ℂ) (hv : star v ⬝ᵥ v = 1)
    (y : ℝ) (hRay : y ≤ quad T v) :
    y^5 ≤ (T^5).trace.re + (P^5).trace.re := by
  obtain ⟨i, hi⟩ := ray_le hT v hv
  let U := hT.eigenvectorUnitary
  let w := (U : Matrix n n ℂ).col
  have hdiag (j : n) : quad (T^5) (w j) = quad T (w j) ^ 5 := by
    have h1 : quad T (w j) = hT.eigenvalues j := by simpa using diag_pow hT 1 j
    rw [h1, diag_pow hT]
  have hpos (j : n) : 0 ≤ quad (T^5) (w j) + quad (P^5) (w j) := by
    rw [hdiag j]
    exact psd_single hP hTP _ (col_unit U j)
  rw [trace_quad U, trace_quad U (P^5), ← Finset.sum_add_distrib]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => quad (T^5) (w j) + quad (P^5) (w j))
    (fun j _ => hpos j) (Finset.mem_univ i))
  change y^5 ≤ quad (T^5) (w i) + quad (P^5) (w i)
  rw [show quad (T^5) (w i) = hT.eigenvalues i ^ 5 from diag_pow hT 5 i]
  refine le_add_of_le_of_nonneg ((show Odd 5 from ⟨2, rfl⟩).strictMono_pow.monotone (hRay.trans hi)) ?_
  exact le_trans (pow_nonneg (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg (w i))).1 5)
    (psd_jensen5 hP _ (col_unit U i))

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma swap_trace_pow (A : Matrix n m ℂ) (B : Matrix m n ℂ) (k : ℕ) :
    ((A*B)^(k+1)).trace = ((B*A)^(k+1)).trace := by
  have eq (l : ℕ) : (A*B)^l * A = A * (B*A)^l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ', Matrix.mul_assoc, ih, pow_succ' (B*A), Matrix.mul_assoc, Matrix.mul_assoc]
  rw [pow_succ, ← Matrix.mul_assoc, eq, Matrix.trace_mul_cycle, ← pow_succ']

theorem gram_majorant [Nonempty n] (hT : T.IsHermitian) (U : Matrix n m ℂ)
    (hTU : (T + U*Uᴴ).PosSemidef) (v : n → ℂ) (hv : star v ⬝ᵥ v = 1)
    (y : ℝ) (hRay : y ≤ (star v ⬝ᵥ T *ᵥ v).re) :
    y^5 ≤ (T^5).trace.re + ((Uᴴ*U)^5).trace.re := by
  rw [← swap_trace_pow U Uᴴ 4]
  exact majorant hT (Matrix.posSemidef_self_mul_conjTranspose U) hTU v hv y hRay

end G12.Spectral
#print axioms G12.Spectral.gram_majorant
