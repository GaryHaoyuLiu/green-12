import G12.Spectral
open Matrix Unitary
open scoped ComplexOrder ComplexConjugate Matrix

namespace G12.Block
variable {n m : Type*} [Fintype n] [Fintype m]

lemma fromBlocks_trace (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix m n ℂ) (Q : Matrix m m ℂ) :
    (fromBlocks A B C Q).trace = A.trace + Q.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

lemma rot {i j k l o : Type*} [Fintype i] [Fintype j] [Fintype k] [Fintype l] [Fintype o]
    (A : Matrix i j ℂ) (B : Matrix j k ℂ) (C : Matrix k l ℂ)
    (D : Matrix l o ℂ) (E : Matrix o i ℂ) :
    (A*B*C*D*E).trace = (B*C*D*E*A).trace := by
  rw [Matrix.trace_mul_comm (B*C*D*E) A]
  simp only [Matrix.mul_assoc]

variable [DecidableEq n] [DecidableEq m]

set_option maxHeartbeats 900000 in
theorem block_words (A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix m n ℂ) (Q : Matrix m m ℂ) :
    ((fromBlocks A B C Q)^5).trace = (A^5).trace + (Q^5).trace + 5 * (
      (A^3*B*C).trace + (Q^3*C*B).trace +
      (A^2*B*Q*C).trace + (Q^2*C*A*B).trace +
      (A*B*C*B*C).trace + (Q*C*B*C*B).trace) := by
  simp only [pow_succ, pow_zero, one_mul, fromBlocks_multiply, fromBlocks_trace, 
    Matrix.add_mul, trace_add]
  rw [rot A A B C A]
  rw [rot A B C A A]
  rw [rot B C A A A]
  rw [rot C A A A B]
  rw [rot Q Q C B Q]
  rw [rot Q C B Q Q]
  rw [rot C B Q Q Q]
  rw [rot B Q Q Q C]
  rw [rot A B Q C A]
  rw [rot B Q C A A]
  rw [rot Q C A A B]
  rw [rot C A A B Q]
  rw [rot Q C A B Q]
  rw [rot C A B Q Q]
  rw [rot A B Q Q C]
  rw [rot B Q Q C A]
  rw [rot B C B C A]
  rw [rot C B C A B]
  rw [rot B C A B C]
  rw [rot C A B C B]
  rw [rot C B C B Q]
  rw [rot B C B Q C]
  rw [rot C B Q C B]
  rw [rot B Q C B C]
  ring

noncomputable def rd (a : n → ℝ) : Matrix n n ℂ := diagonal (fun i => (a i : ℂ))

lemma rd_pow (a : n → ℝ) (k : ℕ) : (rd a)^k = rd (fun i => a i ^ k) := by
  unfold rd
  rw [diagonal_pow]
  congr 1
  funext i
  simp

lemma rd_mul (a b : n → ℝ) : rd a * rd b = rd (fun i => a i * b i) := by
  simp [rd, diagonal_mul_diagonal]

omit [Fintype n] in
lemma rd_one : rd (fun _ : n => 1) = 1 := by
  simp [rd]

lemma rd_trace (a : n → ℝ) : (rd a).trace.re = ∑ i, a i := by
  simp [rd]

lemma mixed_word (a : n → ℝ) (c : m → ℝ) (X : Matrix n m ℂ) :
    (rd a * X * rd c * Xᴴ).trace.re =
      ∑ i, ∑ j, a i * c j * Complex.normSq (X i j) := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rd, rd, mul_diagonal, diagonal_mul, conjTranspose_apply]
  simp [Complex.normSq_apply]
  ring

lemma mixed_pow (a : n → ℝ) (c : m → ℝ) (X : Matrix n m ℂ) (k l : ℕ) :
    ((rd a)^k * X * (rd c)^l * Xᴴ).trace.re =
      ∑ i, ∑ j, a i ^ k * c j ^ l * Complex.normSq (X i j) := by
  rw [rd_pow, rd_pow, mixed_word]

noncomputable def F (u v d : ℝ) :=
    (u^3 + v^3 + u^2*v + v^2*u + u*d^2 + v*d^2)

set_option maxHeartbeats 1200000 in
theorem diagonal_words (a d : n → ℝ) (c : m → ℝ) (X : Matrix n m ℂ)
    (hX : X * Xᴴ = rd (fun i => (d i)^2)) :
    ((fromBlocks (rd a) X Xᴴ (rd c))^5).trace.re = 
      (∑ i, a i^5) + (∑ j, c j^5) + 5 *
      ∑ i, ∑ j, F (a i) (c j) (d i) * Complex.normSq (X i j) := by
  have h1 := mixed_pow a c X 3 0
  have h2 := mixed_pow a c X 0 3
  have h4 := mixed_pow a c X 1 2
  have h5 := mixed_word (fun i => a i * d i^2) (fun _ => 1) X
  have h6 := mixed_word (fun i => d i^2) c X
  simp only [pow_zero, pow_one, one_mul, mul_one, Matrix.mul_one, Matrix.one_mul, rd_one] at h1 h2 h4 h5
  rw [← rd_mul, ← hX, ← Matrix.mul_assoc] at h5
  rw [← hX] at h6
  rw [block_words]
  have p2 : ((rd c)^3 * Xᴴ * X).trace = (X * (rd c)^3 * Xᴴ).trace := trace_mul_cycle _ _ _
  have p4 : ((rd c)^2 * Xᴴ * rd a * X).trace = (rd a * X * (rd c)^2 * Xᴴ).trace := by
    rw [Matrix.mul_assoc _ (rd a) X, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have p6 : (rd c * Xᴴ * X * Xᴴ * X).trace = (X * Xᴴ * X * rd c * Xᴴ).trace := by
    rw [Matrix.mul_assoc _ Xᴴ X, Matrix.mul_assoc _ X _, trace_mul_comm (rd c * Xᴴ)]
    simp only [Matrix.mul_assoc]
  rw [p2, p4, p6]
  have h3 := mixed_pow a c X 2 1
  simp only [pow_one] at h3
  simp only [Complex.add_re, Complex.mul_re, show (5:ℂ).re = 5 by norm_num, show (5:ℂ).im = 0 by norm_num, zero_mul, sub_zero, 
    h1, h2, h3, h4, h5, h6]
  rw [rd_pow, rd_pow, rd_trace, rd_trace]
  congr 2
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold F
  ring

theorem rotate_right (A : Matrix n n ℂ) (B : Matrix n m ℂ) (Q : Matrix m m ℂ)
    (V : Matrix m m ℂ) (hV : V * Vᴴ = 1) :
    ((fromBlocks A B Bᴴ Q)^5).trace =
    ((fromBlocks A (B*V) (B*V)ᴴ (Vᴴ*Q*V))^5).trace := by
  let L := fromBlocks (1 : Matrix n n ℂ) 0 0 Vᴴ
  let R := fromBlocks (1 : Matrix n n ℂ) 0 0 V
  let M := fromBlocks A B Bᴴ Q
  have h : R * L = 1 := by simp [R, L, fromBlocks_multiply, hV]
  have eq : L * M * R = fromBlocks A (B*V) (B*V)ᴴ (Vᴴ*Q*V) := by
    simp [L, R, M, fromBlocks_multiply, conjTranspose_mul]
  rw [← eq, Matrix.mul_assoc L M R, G12.Spectral.swap_trace_pow L (M*R) 4,
    Matrix.mul_assoc, h, Matrix.mul_one]

omit [DecidableEq n] [Fintype n] in
lemma preserved (B : Matrix n m ℂ) (V : Matrix m m ℂ) (hV : V * Vᴴ = 1) :
    (B*V) * (B*V)ᴴ = B * Bᴴ := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul]

theorem reduced (a d : n → ℝ) (Q : Matrix m m ℂ) (B : Matrix n m ℂ)
    (hX : B * Bᴴ = rd (fun i => (d i)^2)) (hQ : Q.PosSemidef) :
    ∃ (c : m → ℝ) (X : Matrix n m ℂ), (∀ j, 0 ≤ c j) ∧
      (Q^5).trace.re = (∑ j, c j^5) ∧ X * Xᴴ = rd (fun i => (d i)^2) ∧
      ((fromBlocks (rd a) B Bᴴ Q)^5).trace.re =
      (∑ i, a i^5) + (∑ j, c j^5) + 5 *
      ∑ i, ∑ j, F (a i) (c j) (d i) * Complex.normSq (X i j) := by
  let h := hQ.isHermitian
  let V := (h.eigenvectorUnitary : Matrix m m ℂ)
  have hV : V * Vᴴ = 1 := h.eigenvectorUnitary.property.2
  have he : Vᴴ * Q * V = rd h.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, conjTranspose_conjTranspose, star_eq_conjTranspose,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def, rd] using h.conjStarAlgAut_star_eigenvectorUnitary
  have hx : (B*V)*(B*V)ᴴ = rd (fun i => (d i)^2) := (preserved B V hV).trans hX
  refine ⟨h.eigenvalues, B*V, hQ.eigenvalues_nonneg, ?_, hx, ?_⟩
  · rw [G12.Spectral.trace_quad h.eigenvectorUnitary]
    exact Finset.sum_congr rfl fun i _ => G12.Spectral.diag_pow h 5 i
  · rw [rotate_right (rd a) B Q V hV, he]
    exact diagonal_words a d h.eigenvalues (B*V) hx

end G12.Block
#print axioms G12.Block.reduced
