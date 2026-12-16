import G12.MemoryHost
noncomputable section
namespace G12.Memory
open Finset Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable (W : n → n → ℝ)
local notation "N" => (Fintype.card n:ℝ)

private lemma tr_real'' {i j : Type*} (M : Matrix i j ℝ) : Mᴴ=Mᵀ := by ext; rfl
lemma proj_symm (d : ℝ) : (proj W d)ᵀ = proj W d := by simp [proj,transpose_mul]
lemma memory_symm : (memory W)ᵀ = memory W := by simp [memory,transpose_mul]

def residual (d : ℝ) := d⁻¹ • memory W - proj W d

theorem residual_psd (hw : ∀ a b, 0 ≤ W a b) (d : ℝ) (hp : 0 < d)
    (hd : edgeRegular W d) (row : ∀ x, ∑ a, W x a = N) :
    (residual W d).PosSemidef := by
  let S := d⁻¹ • memory W
  let P := proj W d
  have sp : S*P=P := by
    have hn : d ≠ 0 := ne_of_gt hp
    simp only [S,P,Matrix.smul_mul,proj_eigen W hw d hd,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have ps : P*S=P := by
    have hs := congrArg Matrix.transpose sp
    simpa only [transpose_mul, P, proj_symm, S,transpose_smul,memory_symm] using hs
  have pp := proj_idem W d hp hd row
  change P*P=P at pp
  have hS : S.PosSemidef := by
    unfold S memory
    apply PosSemidef.smul _ (by positivity)
    simpa only [tr_real'',transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self ((factor W)ᵀ)
  have h := hS.conjTranspose_mul_mul_same (1-P)
  rw [tr_real'',transpose_sub,transpose_one,show Pᵀ=P from proj_symm W d,
      Matrix.sub_mul,Matrix.one_mul,ps,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sp,pp,sub_self,sub_zero] at h
  exact h

lemma square_root_real {i : Type*} [Fintype i] [DecidableEq i] (R : Matrix i i ℝ)
    (hR : R.PosSemidef) : ∃ F : Matrix i i ℝ, Fᵀ=F ∧ F*F=R := by
  obtain ⟨U,r,hU,hU',hdiag⟩ := diagonal_basis R hR.1
  have hn (i : _) : 0 ≤ r i := by
    have h := hR.conjTranspose_mul_mul_same U
    rw [tr_real'',hdiag] at h
    simpa using h.diag_nonneg (i:=i)
  have he : U*diagonal r*Uᵀ=R := by
    rw [←hdiag]
    calc
      _ = (U*Uᵀ)*R*(U*Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hU]
  let F := U * diagonal (fun i => √(r i)) * Uᵀ
  refine ⟨F,?_,?_⟩
  · simp [F,transpose_mul,Matrix.mul_assoc]
  · calc
      F*F = U * ((diagonal fun i => √(r i))*(Uᵀ*U)*(diagonal fun i => √(r i))) * Uᵀ := by
        simp only [F,Matrix.mul_assoc]
      _ = R := by
        rw [hU',mul_one,Matrix.diagonal_mul_diagonal]
        simpa only [Real.mul_self_sqrt (hn _)] using he

def interaction (d : ℝ) : Matrix n n ℝ :=
    (scaledLift W d)ᵀ * (flipMat (n:=n) * (residual W d * (flipMat (n:=n) * scaledLift W d)))

theorem memory_bound (hw : ∀ x a, 0 ≤ W x a) (d s : ℝ) (hp : 0 < d) (hs : 0 ≤ s)
    (hd : edgeRegular W d) (row : ∀ x, ∑ a, W x a = N)
    (spec : (s • (1 : Matrix (n×n) (n×n) ℝ) - residual W d).PosSemidef) :
    let A := (N*d)⁻¹ • base W
    (A^5).trace - 5*s^3*(interaction W d).trace -
      (5/2)*s*((Rect.op W ^ 4).trace/d^4-(A^4).trace) ≤ (Rect.op W ^ 5).trace/d^5 := by
  obtain ⟨F,hF,hFF⟩ := square_root_real (residual W d) (residual_psd W hw d hp hd row)
  have hf : F*Fᵀ + proj W d = d⁻¹ • memory W := by
    rw [hF,hFF,residual,sub_add_cancel]
  have hspec : (s • 1 - Fᵀ*F).PosSemidef := by rwa [hF,hFF]
  have h := memory_host W hw d s hp hs F hf hspec
  let B := (scaledLift W d)ᵀ * (flipMat * F)
  have hrel : B*Bᵀ = interaction W d := by
    calc
      B*Bᵀ = (scaledLift W d)ᵀ * (flipMat (n:=n) * ((F*Fᵀ) * (flipMat (n:=n) * scaledLift W d))) := by
        simp only [B,transpose_mul,transpose_transpose,flip_transpose,Matrix.mul_assoc]
      _ = _ := by rw [hF,hFF]; rfl
  let A := (N*d)⁻¹ • base W
  change (A^5).trace - 5*s^3*(B*Bᵀ).trace -
    (5/2)*s*((Rect.op W ^ 4).trace/d^4-(A^4).trace) ≤ (Rect.op W ^ 5).trace/d^5 at h
  rwa [←hrel]

#print axioms residual_psd
#print axioms memory_bound
end G12.Memory

namespace G12.Finite
open Finset
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

theorem green_of_memory (A : Finset G) (he : A.Nonempty) (d s : ℝ) (hp : 0 < d) (hs : 0 ≤ s)
    (hd : Memory.edgeRegular (host (dens A)) d)
    (spec : (s • (1 : Matrix (G×G) (G×G) ℝ) - Memory.residual (host (dens A)) d).PosSemidef)
    (large :
      let W := host (dens A)
      let P := (((Fintype.card G : ℝ)*d)⁻¹) • Memory.base W
      1/d^5 ≤ (P^5).trace -5*s^3*(Memory.interaction W d).trace
        -(5/2)*s*((Rect.op W ^4).trace/d^4-(P^4).trace)) :
    A.card^15 ≤ (Fintype.card G)^5 * cyclicCount A := by
  letI : Nonempty G := ⟨he.choose⟩
  have hr := Memory.memory_bound (host (dens A)) (fun _ _ => densNN A _) d s hp hs hd
    (host_row _ (densMean A he)) spec
  have h := large.trans hr
  have h' := (div_le_div_iff_of_pos_right (pow_pos hp 5 : 0 < d^5)).mp h
  rw [cyclic_eq,count_iff A he,host_trace _ (densNN A)]
  exact h'

#print axioms green_of_memory
end G12.Finite

