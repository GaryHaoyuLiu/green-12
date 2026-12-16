import G12.Memory
import G12.BigTrace
import Mathlib.Data.Real.StarOrdered
noncomputable section
namespace G12.Memory
open Finset Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable (W : n → n → ℝ)
local notation "N" => (Fintype.card n:ℝ)

def lift : Matrix (n×n) n ℝ := of fun i x => if i.1=x then g W i.1 i.2 else 0

def base : Matrix n n ℝ := of fun x y => (g W x y)^2

lemma g_comm (x y : n) : g W x y = g W y x := by
  simp only [g,mul_comm (W x _) (W y _)]

lemma lift_lift (d : ℝ) (hd : edgeRegular W d)
    (row : ∀ x, ∑ a, W x a = N) :
    (lift W)ᵀ * lift W = (N*d) • (1 : Matrix n n ℝ) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · by_cases h : x=y
    · subst y
      simpa [lift,Matrix.one_apply, sq] using row_mass W d hd row x
    · simp [lift,h,Matrix.one_apply]
  · intro a _ ha
    simp [lift,ha]
  · simp

lemma lift_flip : (lift W)ᵀ * (flipMat (n:=n) * lift W) = base W := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply,swap_mul]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp [lift,base, g_comm W y x,sq]
    · intro a _ ha
      simp [lift,ha]
    · simp
  · intro a _ ha
    simp [lift,ha]
  · simp

lemma memory_lift (hw : ∀ a b, 0 ≤ W a b) (d : ℝ) (hd : edgeRegular W d) :
    memory W * lift W = d • lift W := by
  ext i x
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases he : i.1 = x
  · rw [←he]
    rw [Finset.sum_eq_single i.1]
    · simp only [mem_entries W hw,lift,of_apply,if_pos rfl,if_true,Matrix.smul_apply,smul_eq_mul]
      exact block_stationary W d hd i.1 i.2
    · intro a _ ha
      simp [mem_entries W hw,Ne.symm ha]
    · simp
  · rw [show (d • lift W) i x = 0 by simp [lift,he]]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_cases ha : i.1 = a
    · have hax : ¬a=x := fun h => he (ha.trans h)
      simp [lift,hax]
    · simp [mem_entries W hw,ha]

lemma base_gram :
    base W = ((of fun (i : n×n) (x : n) => W x i.1 * W x i.2 / N):Matrix (n×n) n ℝ)ᵀ *
             (of fun (i : n×n) (x : n) => W x i.1 * W x i.2 / N) := by
  ext x y
  simp only [base,of_apply,g,sq,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
    div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma base_psd : (base W).PosSemidef := by
  rw [base_gram]
  simpa [Matrix.conjTranspose, star_trivial] using Matrix.posSemidef_conjTranspose_mul_self
    ((of fun (i : n×n) (x : n) => W x i.1 * W x i.2 / N):Matrix (n×n) n ℝ)

def proj (d : ℝ) : Matrix (n×n) (n×n) ℝ := (N*d)⁻¹ • (lift W * (lift W)ᵀ)

lemma proj_idem (d : ℝ) (hp : 0 < d) (hd : edgeRegular W d)
    (row : ∀ x, ∑ a, W x a = N) : proj W d * proj W d = proj W d := by
  unfold proj
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : lift W * (lift W)ᵀ * (lift W * (lift W)ᵀ) =
      lift W * ((lift W)ᵀ * lift W) * (lift W)ᵀ := by simp only [Matrix.mul_assoc]
  rw [h,lift_lift W d hd row,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,smul_smul]
  have hn : N*d ≠ 0 := by positivity
  congr 1
  field_simp

lemma proj_eigen (hw : ∀ a b, 0 ≤ W a b) (d : ℝ) (hd : edgeRegular W d) :
    memory W * proj W d = d • proj W d := by
  unfold proj
  rw [Matrix.mul_smul,←Matrix.mul_assoc,memory_lift W hw d hd,Matrix.smul_mul]
  simp only [smul_smul]
  congr 1
  ring

lemma proj_comp (d : ℝ) (k : ℕ) :
    (((flipMat (n:=n) * proj W d)^(k+1)).trace) = ((((N*d)⁻¹ • base W)^(k+1)).trace) := by
  let X : Matrix (n×n) n ℝ := (N*d)⁻¹ • (flipMat (n:=n) * lift W)
  let Y := (lift W)ᵀ
  have h1 : X*Y = flipMat (n:=n) * proj W d := by
    simp [X,Y,proj,Matrix.mul_smul, Matrix.smul_mul,Matrix.mul_assoc]
  have h2 : Y*X = (N*d)⁻¹ • base W := by
    simp [X,Y,Matrix.mul_smul,lift_flip]
  rw [←h1,←h2]
  have h (m : ℕ) : (X*Y)^m * X = X * (Y*X)^m := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ,pow_succ]
      calc
        ((X*Y)^m * (X*Y))*X = ((X*Y)^m*X)*(Y*X) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hm,Matrix.mul_assoc]
  rw [pow_succ]
  rw [← Matrix.mul_assoc, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

#print axioms memory_lift
#print axioms base_psd
#print axioms proj_idem
#print axioms proj_eigen
#print axioms proj_comp
end G12.Memory

