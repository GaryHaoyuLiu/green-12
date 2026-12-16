import G12.MemoryTrace
noncomputable section
namespace G12.Memory
open Matrix Finset
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma pair_word (a : n → ℝ) (c : m → ℝ) (B : Matrix n m ℝ) (p q : ℕ) :
    ((diagonal a)^p * B * (diagonal c)^q * Bᵀ).trace =
    ∑ i, ∑ j, (a i)^p * (c j)^q * (B i j)^2 := by
  simp only [diagonal_pow, Pi.pow_apply, Matrix.trace, diag_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, ←ite_mul, ite_mul, mul_ite, mul_zero, zero_mul]
  simp
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private lemma gram_symm_real (B : Matrix n m ℝ) (i j : n) :
    (B*Bᵀ) i j = (B*Bᵀ) j i := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

private lemma gram_diag_word (a : n → ℝ) (B : Matrix n m ℝ) :
    (diagonal a * (B*Bᵀ) * (B*Bᵀ)).trace =
    ∑ i, ∑ j, a i * ((B*Bᵀ) i j)^2 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by
    rw [Matrix.diagonal_mul,gram_symm_real B j i]
    ring

private lemma gram_trace (B : Matrix n m ℝ) :
    (B*Bᵀ).trace = ∑ i, ∑ j, (B i j)^2 := by
  simp [Matrix.trace,Matrix.mul_apply,sq]

private lemma fourth_pos (a c : ℝ) : 0 ≤ a^2+a*c+c^2 := by
  nlinarith [sq_nonneg (a+c),sq_nonneg a,sq_nonneg c]

private lemma fifth_lo (a c s : ℝ) (ha : 0 ≤ a) (hc : -s ≤ c) (_hs : 0 ≤ s) :
    -s^3 ≤ a^3+a^2*c+a*c^2+c^3 := by
  have h₁ := mul_nonneg ha (sq_nonneg (a+c))
  have h₂ := mul_nonneg ha (sq_nonneg a)
  have h₃ := mul_nonneg ha (sq_nonneg c)
  have h₄ := (Odd.pow_le_pow (by decide : Odd 3)).mpr hc
  rw [show (-s)^3 = -(s^3) by ring] at h₄
  linarith

set_option maxHeartbeats 1700000 in
theorem diagTraceBound (a : n → ℝ) (c : m → ℝ) (B : Matrix n m ℝ) (s : ℝ)
    (hs : 0 ≤ s) (ha : ∀ i, 0 ≤ a i) (hc : ∀ j, -s ≤ c j) :
    let H := fromBlocks (diagonal a) B Bᵀ (diagonal c)
    ((diagonal a)^5).trace - 5*s^3*(B*Bᵀ).trace
      - (5/2)*s*((H^4).trace - ((diagonal a)^4).trace) ≤ (H^5).trace := by
  let A := diagonal a
  let D := diagonal c
  let H := fromBlocks A B Bᵀ D
  change (A^5).trace - 5*s^3*(B*Bᵀ).trace - (5/2)*s*((H^4).trace - (A^4).trace) ≤ (H^5).trace
  have hp (p q : ℕ) := pair_word a c B p q
  change ∀ (p q : ℕ), (A^p * B * D^q * Bᵀ).trace =
    ∑ i, ∑ j, (a i)^p * (c j)^q * (B i j)^2 at hp
  have p20 := hp 2 0
  have p11 := hp 1 1
  have p02 := hp 0 2
  have p30 := hp 3 0
  have p21 := hp 2 1
  have p12 := hp 1 2
  have p03 := hp 0 3
  simp only [pow_zero,pow_one,mul_one,one_mul,pow_succ,←Matrix.mul_assoc,Matrix.mul_one,Matrix.one_mul] at p20 p11 p02 p30 p21 p12 p03
  have h₄ : 2*(B*Bᵀ*B*Bᵀ).trace + (D^4).trace ≤ (H^4).trace - (A^4).trace := by
    have h := tr4_block A B Bᵀ D
    change (H^4).trace = _ at h
    rw [p20,p11,p02] at h
    have hp₄ : 0 ≤ ∑ i, ∑ j, ((a i)^2 + (a i)*(c j) + (c j)^2)*(B i j)^2 :=
      sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (fourth_pos _ _) (sq_nonneg _)
    simp only [add_mul,sum_add_distrib,pow_succ,pow_zero,one_mul] at hp₄
    simp only [pow_succ,pow_zero,one_mul] at h ⊢
    linarith
  have h₅ := tr5_block A B Bᵀ D
  change (H^5).trace = _ at h₅
  rw [p30,p21,p12,p03] at h₅
  have hrot := (tr5rot D Bᵀ B Bᵀ B).symm
  have hrot₀ := tr5rot B Bᵀ B D Bᵀ
  have hrot₁ := tr5rot Bᵀ B D Bᵀ B
  have hrot₂ := tr5rot B D Bᵀ B Bᵀ
  rw [hrot₀,hrot₁,hrot₂] at h₅
  have hp₅ : ∑ i, ∑ j, -(s^3)*(B i j)^2 ≤
      ∑ i, ∑ j, ((a i)^3 + (a i)^2*(c j) + (a i)*(c j)^2 + (c j)^3)*(B i j)^2 := by
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (fifth_lo _ _ _ (ha i) (hc j) hs) (sq_nonneg _)
  simp only [add_mul,sum_add_distrib,pow_succ,pow_zero,one_mul] at hp₅
  rw [show (∑ i, ∑ j, -(s*s*s)*(B i j*B i j)) = -(s^3)*(B*Bᵀ).trace by
    rw [gram_trace]; simp only [sq,mul_sum]; ring] at hp₅
  have ha₄ : 0 ≤ (A*B*Bᵀ*B*Bᵀ).trace := by
    rw [show A*B*Bᵀ*B*Bᵀ = A*(B*Bᵀ)*(B*Bᵀ) by simp only [Matrix.mul_assoc]]
    rw [gram_diag_word]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (ha i) (sq_nonneg _)
  have hd₄ : -s*(B*Bᵀ*B*Bᵀ).trace ≤ (D*Bᵀ*B*Bᵀ*B).trace := by
    rw [trace_mul_comm (B*Bᵀ*B) Bᵀ]
    rw [show Bᵀ*(B*Bᵀ*B)=(Bᵀ)*B*(Bᵀ)*B by simp only [Matrix.mul_assoc]]
    rw [show D*Bᵀ*B*Bᵀ*B = D*(Bᵀ*B)*(Bᵀ*B) by simp only [Matrix.mul_assoc]]
    rw [show Bᵀ*B*Bᵀ*B = (diagonal (fun _ => (1:ℝ)) * ((Bᵀ)*B) * ((Bᵀ)*B)) by simp [Matrix.mul_assoc]]
    have h0 := gram_diag_word (fun _ : m => (1:ℝ)) Bᵀ
    have h1 := gram_diag_word c Bᵀ
    simp only [transpose_transpose,one_mul] at h0 h1
    rw [h0,h1]
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
  have hd₅ : -s*(D^4).trace ≤ (D^5).trace := by
    simp only [D,diagonal_pow,Matrix.trace_diagonal,Pi.pow_apply,mul_sum]
    exact sum_le_sum fun i _ => by
      rw [pow_succ' _ 4]
      exact mul_le_mul_of_nonneg_right (hc i) (by positivity)
  have hd₄pos : 0 ≤ (D^4).trace := by
    simp only [D,diagonal_pow,Matrix.trace_diagonal,Pi.pow_apply]
    exact sum_nonneg fun i _ => by positivity
  have hk : 0 ≤ (B * Bᵀ * B * Bᵀ).trace := by
    rw [show B * Bᵀ * B * Bᵀ = diagonal (fun _ => (1:ℝ)) * (B*Bᵀ) * (B*Bᵀ) by simp [Matrix.mul_assoc]]
    rw [gram_diag_word]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity
  have hcomb := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (5/2)*s by positivity)
  simp only [pow_succ,pow_zero,one_mul] at hd₅ hd₄pos hcomb ⊢
  let e : ℝ := (D*D*D*D).trace
  have hm := mul_nonneg hs hd₄pos
  have h6 : -5*s*(B*Bᵀ*B*Bᵀ).trace - s*e ≤ 5*(D*Bᵀ*B*Bᵀ*B).trace + (D*D*D*D*D).trace := by
    dsimp only [e]
    linarith only [hd₄,hd₅]
  have h7 : -(5/2)*s*((H*H*H*H).trace - (A*A*A*A).trace) ≤
      -5*s*(B*Bᵀ*B*Bᵀ).trace-s*e := by
    dsimp only [e]
    linarith only [hcomb,hm]
  have h8 := h7.trans h6
  simp only [pow_succ,pow_zero,one_mul] at hp₅
  simp only [pow_succ,pow_zero,one_mul] at h₅
  linear_combination -h₅ + 5*hp₅ + 5*ha₄ + h8

#print axioms diagTraceBound
end G12.Memory

