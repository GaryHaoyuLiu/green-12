import G12.MemoryGeneral
import G12.CornerCount
noncomputable section
namespace G12.Memory
open Finset Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable (W : n → n → ℝ)
local notation "N" => (Fintype.card n:ℝ)

theorem flip_shift_psd : ((1 : Matrix (n×n) (n×n) ℝ) + flipMat).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply IsHermitian.ext
    intro i j
    simp [flipMat,Matrix.one_apply,eq_comm,and_comm]
  · intro v
    have h : ∑ i : n×n, v (i.2,i.1)^2 = ∑ i : n×n, v i^2 := by
      rw [←(Equiv.prodComm n n).sum_comp (fun i => v i^2)]
      rfl
    have h₁ : 0 ≤ ∑ i : n×n, (v i + v (i.2,i.1))^2 := sum_nonneg fun _ _ => sq_nonneg _
    have h₂ (i : n×n) : (flipMat *ᵥ v) i = v (i.2,i.1) := by
      rw [Matrix.mulVec, dotProduct,Finset.sum_eq_single (i.2,i.1)]
      · simp [flipMat]
      · intro b _ hb
        simp only [flipMat,of_apply]
        have h : ¬(i.1=b.2 ∧ i.2=b.1) := by
          rintro ⟨h1,h2⟩
          exact hb (Prod.ext h2.symm h1.symm)
        simp [h]
      · simp
    simp only [star_trivial, Matrix.add_mulVec,Matrix.one_mulVec,dotProduct,Pi.add_apply,h₂,mul_add,Finset.sum_add_distrib]
    have hh (i : n×n) : (v i+v (i.2,i.1))^2 = (v i)^2+2*(v i*v (i.2,i.1))+(v (i.2,i.1))^2 := by ring
    simp only [hh,Finset.sum_add_distrib,←Finset.mul_sum,h,sq] at h₁
    simp only [sq] at h
    linarith

def scaledLift (d : ℝ) : Matrix (n×n) n ℝ := (√(N*d))⁻¹ • lift W

lemma scaledLift_prod (d : ℝ) (hd : 0 < d) :
    scaledLift W d * (scaledLift W d)ᵀ = proj W d := by
  have hp : 0 ≤ N*d := by positivity
  have he : (√(N*d))⁻¹ * (√(N*d))⁻¹ = (N*d)⁻¹ := by rw [←mul_inv, Real.mul_self_sqrt hp]
  simp only [scaledLift,proj,Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,he]

lemma scaledLift_flip (d : ℝ) (hd : 0 < d) :
    (scaledLift W d)ᵀ * (flipMat * scaledLift W d) = (N*d)⁻¹ • base W := by
  have hp : 0 ≤ N*d := by positivity
  have he : (√(N*d))⁻¹ * (√(N*d))⁻¹ = (N*d)⁻¹ := by rw [←mul_inv, Real.mul_self_sqrt hp]
  simp only [scaledLift,Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,he,lift_flip]

variable {m : Type*} [Fintype m] [DecidableEq m]
def join (L : Matrix (n×n) n ℝ) (F : Matrix (n×n) m ℝ) : Matrix (n×n) (n⊕m) ℝ :=
  of fun i j => Sum.elim (L i) (F i) j

lemma join_prod (L : Matrix (n×n) n ℝ) (F : Matrix (n×n) m ℝ) :
    join L F * (join L F)ᵀ = L*Lᵀ + F*Fᵀ := by
  ext i j
  simp [join,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type]

lemma flip_herm : (flipMat (n:=n)).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [flipMat,eq_comm,and_comm]

lemma flip_transpose : (flipMat (n:=n))ᵀ = flipMat := by
  ext i j
  simp [flipMat,eq_comm,and_comm]

lemma join_reverse (L : Matrix (n×n) n ℝ) (F : Matrix (n×n) m ℝ) :
    (join L F)ᵀ * (flipMat * join L F) =
    fromBlocks (Lᵀ*(flipMat*L)) (Lᵀ*(flipMat*F)) ((Lᵀ*(flipMat*F))ᵀ) (Fᵀ*(flipMat*F)) := by
  have hb : ((Lᵀ*(flipMat*F))ᵀ) = Fᵀ*(flipMat*L) := by
    simp [Matrix.transpose_mul,flip_transpose,Matrix.mul_assoc]
  rw [hb]
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply,swap_mul,join]

lemma trace_cycle_rect {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
    (X : Matrix i j ℝ) (Y : Matrix j i ℝ) (k : ℕ) :
    ((X*Y)^(k+1)).trace = ((Y*X)^(k+1)).trace := by
  have h (m : ℕ) : (X*Y)^m * X = X * (Y*X)^m := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ,pow_succ]
      calc
        ((X*Y)^m * (X*Y))*X = ((X*Y)^m*X)*(Y*X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hm,Matrix.mul_assoc]
  rw [pow_succ,←Matrix.mul_assoc,h,trace_mul_comm,←Matrix.mul_assoc,←pow_succ']

private lemma tr_real' {i j : Type*} (M : Matrix i j ℝ) : Mᴴ=Mᵀ := by
  ext
  rfl

lemma join_herm_D (F : Matrix (n×n) m ℝ) :
    (Fᵀ*(flipMat*F)).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [tr_real',Matrix.transpose_mul,flip_transpose,Matrix.mul_assoc]

theorem memory_host (hw : ∀ x a, 0 ≤ W x a) (d s : ℝ) (hd : 0 < d) (hs : 0 ≤ s)
    (F : Matrix (n×n) m ℝ)
    (hf : F*Fᵀ + proj W d = d⁻¹ • memory W)
    (hfSpec : (s • (1 : Matrix m m ℝ) - Fᵀ*F).PosSemidef) :
    let A := (N*d)⁻¹ • base W
    let B := (scaledLift W d)ᵀ * (flipMat * F)
    (A^5).trace - 5*s^3*(B*Bᵀ).trace -
      (5/2)*s*((Rect.op W ^ 4).trace/d^4 - (A^4).trace) ≤ (Rect.op W ^ 5).trace/d^5 := by
  let L := scaledLift W d
  let X := join L F
  let A := (N*d)⁻¹ • base W
  let B := Lᵀ*(flipMat*F)
  let D := Fᵀ*(flipMat*F)
  have hp : 0 ≤ (N*d)⁻¹ := by positivity
  have ha : A.PosSemidef := (base_psd W).smul hp
  have hdD := join_herm_D F
  change D.IsHermitian at hdD
  have he := (flip_shift_psd (n:=n)).conjTranspose_mul_mul_same F
  rw [show Fᴴ=Fᵀ by ext; rfl] at he
  have hds : (s • (1 : Matrix m m ℝ) + D).PosSemidef := by
    have hh := hfSpec.add he
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc] at hh
    convert hh using 1
    unfold D
    abel
  let H := fromBlocks A B Bᵀ D
  have h := blockTraceBound A B D s hs ha hdD hds
  change (A^5).trace - 5*s^3*(B*Bᵀ).trace - (5/2)*s*((H^4).trace - (A^4).trace) ≤ (H^5).trace at h
  have hH : Xᵀ*(flipMat*X) = H := by
    unfold X H
    rw [join_reverse,show Lᵀ*(flipMat*L)=A from scaledLift_flip W d hd]
  have hX : X*Xᵀ = d⁻¹ • memory W := by
    unfold X
    rw [join_prod,show L*Lᵀ = proj W d from scaledLift_prod W d hd,add_comm,hf]
  have ht (k : ℕ) : (H^(k+1)).trace = (Rect.op W ^(k+1)).trace/d^(k+1) := by
    rw [←hH,trace_cycle_rect,Matrix.mul_assoc,hX,Matrix.mul_smul,smul_pow,trace_smul,smul_eq_mul,
      transfer_trace W hw,inv_pow,div_eq_mul_inv,mul_comm]
  rw [ht 3,ht 4] at h
  exact h

#print axioms memory_host
end G12.Memory

