import G12.MemoryBound
noncomputable section
namespace G12.Memory
open Matrix Finset
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma real_transpose {i j : Type*} (A : Matrix i j ℝ) : Aᴴ=Aᵀ := by
  ext x y
  rfl

lemma diagonal_basis {i : Type*} [Fintype i] [DecidableEq i]
    (A : Matrix i i ℝ) (hA : A.IsHermitian) :
    ∃ (U : Matrix i i ℝ) (a : i → ℝ),
      U*Uᵀ=1 ∧ Uᵀ*U=1 ∧ Uᵀ*A*U=diagonal a := by
  let U : Matrix i i ℝ := hA.eigenvectorUnitary.val
  have h : U*Uᵀ=1 := by
    have h : U*Uᴴ=1 := hA.eigenvectorUnitary.property.2
    rwa [real_transpose] at h
  have h' : Uᵀ*U=1 := by
    have h : Uᴴ*U=1 := hA.eigenvectorUnitary.property.1
    rwa [real_transpose] at h
  refine ⟨U, hA.eigenvalues, h, h', ?_⟩
  have hs : A = U * diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa only [real_transpose,U] using hs
  conv_lhs => rw [hs]
  rw [←Matrix.mul_assoc Uᵀ, ←Matrix.mul_assoc, h', one_mul, Matrix.mul_assoc, h', mul_one]

lemma trace_basis {i : Type*} [Fintype i] [DecidableEq i]
    (M U : Matrix i i ℝ) (h : U*Uᵀ=1) (h' : Uᵀ*U=1) (k : ℕ):
    ((Uᵀ*M*U)^k).trace = (M^k).trace := by
  have H : (Uᵀ*M*U)^k = Uᵀ*M^k*U := by
    induction k with
    | zero => simp [h']
    | succ k ih =>
      rw [pow_succ _ k,pow_succ _ k,ih]
      calc
        _ = Uᵀ * M^k * (U*Uᵀ) * M * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h,mul_one]; simp only [Matrix.mul_assoc]
  rw [H,trace_mul_comm (Uᵀ * M^k) U,←Matrix.mul_assoc,h,one_mul]

theorem blockTraceBound (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix m m ℝ)
    (s : ℝ) (hs : 0 ≤ s) (ha : A.PosSemidef) (hd : D.IsHermitian)
    (hds : (s • (1:Matrix m m ℝ) + D).PosSemidef) :
    let H := fromBlocks A B Bᵀ D
    (A^5).trace - 5*s^3*(B*Bᵀ).trace - (5/2)*s*((H^4).trace-(A^4).trace) ≤ (H^5).trace := by
  obtain ⟨U,a,hU,hU',hA⟩ := diagonal_basis A ha.1
  obtain ⟨V,c,hV,hV',hD⟩ := diagonal_basis D hd
  have ha' : ∀ i, 0 ≤ a i := by
    have h := ha.conjTranspose_mul_mul_same U
    rw [real_transpose,hA] at h
    intro i
    simpa using h.diag_nonneg (i:=i)
  have hc' : ∀ i, -s ≤ c i := by
    have h := hds.conjTranspose_mul_mul_same V
    rw [real_transpose] at h
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
      ←Matrix.mul_assoc,hV',hD] at h
    intro i
    have hi := h.diag_nonneg (i:=i)
    simpa [add_comm, neg_le_iff_add_nonneg] using hi
  let F := fromBlocks U (0:Matrix n m ℝ) (0:Matrix m n ℝ) V
  let H := fromBlocks A B Bᵀ D
  have f1 : F*Fᵀ=1 := by
    simp [F,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_one,hU,hV]
  have f2 : Fᵀ*F=1 := by
    simp [F,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_one,hU',hV']
  let C := Uᵀ * B * V
  have f3 : Fᵀ*H*F=fromBlocks (diagonal a) C Cᵀ (diagonal c) := by
    simp [F,H,C,fromBlocks_transpose,fromBlocks_multiply,hA,hD,Matrix.transpose_mul,Matrix.mul_assoc]
  have ht := diagTraceBound a c C s hs ha' hc'
  change ((diagonal a)^5).trace - 5*s^3*(C*Cᵀ).trace -
    (5/2)*s*(((fromBlocks (diagonal a) C Cᵀ (diagonal c))^4).trace-((diagonal a)^4).trace) ≤
      ((fromBlocks (diagonal a) C Cᵀ (diagonal c))^5).trace at ht
  rw [←f3,trace_basis H F f1 f2 4,trace_basis H F f1 f2 5,←hA,
    trace_basis A U hU hU' 4,trace_basis A U hU hU' 5] at ht
  have htC : (C*Cᵀ).trace = (B*Bᵀ).trace := by
    have he : C*Cᵀ = Uᵀ*(B*Bᵀ)*U := by
      unfold C
      simp only [Matrix.transpose_mul,transpose_transpose,Matrix.mul_assoc]
      rw [←Matrix.mul_assoc V Vᵀ, hV,Matrix.one_mul]
    rw [he,trace_mul_comm (Uᵀ*(B*Bᵀ)) U,←Matrix.mul_assoc,hU,one_mul]
  rw [htC] at ht
  exact ht

#print axioms blockTraceBound
end G12.Memory

