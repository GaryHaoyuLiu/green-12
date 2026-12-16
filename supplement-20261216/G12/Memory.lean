import G12.Rect
noncomputable section
namespace G12.Memory
open Finset Matrix
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable (W : n → n → ℝ)
local notation "N" => (Fintype.card n:ℝ)

def flipMat : Matrix (n×n) (n×n) ℝ :=
  of fun e f => if e.1 = f.2 ∧ e.2 = f.1 then 1 else 0

def factor : Matrix (n×n) (n×n) ℝ :=
  of fun e f => if e.1 = f.1 then √(W f.1 f.2) * W e.2 f.2 / N else 0

def g (x y : n) : ℝ := (∑ a, W x a * W y a) / N

def q (x y z : n) : ℝ := (∑ a, W x a * W y a * W z a) / N

def memory : Matrix (n×n) (n×n) ℝ := factor W * (factor W)ᵀ

omit [Nonempty n] in
lemma swap_mul {m : Type*} (B : Matrix (n×n) m ℝ) (i : n×n) (j : m) :
    (flipMat (n:=n) * B) i j = B (i.2,i.1) j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (i.2,i.1)]
  · simp [flipMat]
  · intro b _ hb
    simp only [flipMat,of_apply]
    have h : ¬ (i.1 = b.2 ∧ i.2 = b.1) := by
      rintro ⟨h1,h2⟩
      exact hb (Prod.ext h2.symm h1.symm)
    simp [h]
  · simp

lemma mem_entries (hw : ∀ x a, 0 ≤ W x a) (u v : n×n) :
    memory W u v = if u.1=v.1 then q W u.1 u.2 v.2 / N else 0 := by
  rw [memory,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u.1]
  · by_cases hh : u.1=v.1
    · rw [if_pos hh]
      simp only [Matrix.transpose_apply,factor,of_apply,if_pos rfl,if_pos hh.symm,if_true]
      simp only [q,div_eq_mul_inv,Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        calc
          _ = (√(W u.1 a) * √(W u.1 a)) * W u.2 a * W v.2 a * N⁻¹ * N⁻¹ := by ring
          _ = _ := by rw [Real.mul_self_sqrt (hw u.1 a)]
    · simp [hh, Ne.symm hh, factor]
  · intro b _ hb
    simp [factor,Ne.symm hb]
  · simp

lemma sqrt_mass (hw : ∀ a b, 0 ≤ W a b) (u : n×n) :
    √(Rect.mass W u) = √(W u.1 u.2) / N := by
  have hn : 0 ≤ N := by positivity
  simp [Rect.mass, Real.sqrt_div (hw _ _), Real.sqrt_sq hn]

lemma factor_rect (hw : ∀ x a, 0 ≤ W x a) :
    (factor W)ᵀ * (flipMat (n:=n) * factor W) = Rect.op W := by
  classical
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,swap_mul,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u.1]
  · rw [Finset.sum_eq_single v.1]
    · simp only [factor,of_apply,if_pos rfl,if_true]
      simp only [Rect.op,of_apply,sqrt_mass W hw,Rect.kern]
      ring
    · intro j _ hj
      simp [factor,hj]
    · simp
  · intro i _ hi
    simp [factor,hi]
  · simp

omit [Nonempty n] in
lemma cyclic_pow (X Y : Matrix (n×n) (n×n) ℝ) (k : ℕ) :
    ((X * Y)^k).trace = ((Y * X)^k).trace := by
  have h (m : ℕ) : (X*Y)^m * X = X * (Y*X)^m := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ,pow_succ,←mul_assoc,hm]
      ac_rfl
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ,←mul_assoc,h,Matrix.trace_mul_comm,
      ←mul_assoc,←pow_succ']

theorem transfer_trace (hw : ∀ x a, 0 ≤ W x a) (k : ℕ) :
    (((flipMat (n:=n) * memory W)^k).trace) = (((Rect.op W)^k).trace) := by
  rw [memory,←mul_assoc,←factor_rect W hw]
  exact cyclic_pow _ _ _

lemma dg (x a : n) :
    N * Rect.deg W (x,a) = ∑ y, W y a * g W x y := by
  simp only [Rect.deg,Rect.kern,Rect.mass,g,Fintype.sum_prod_type,mul_sum,
    div_eq_mul_inv,Finset.sum_mul]
  have hn : N ≠ 0 := by positivity
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  field_simp

def edgeRegular (d : ℝ) := ∀ x a, W x a ≠ 0 → Rect.deg W (x,a) = d

theorem block_stationary (d : ℝ) (hd : edgeRegular W d) (x y : n) :
    (∑ z, (q W x y z / N) * g W x z) = d * g W x y := by
  have hn : N ≠ 0 := by positivity
  calc
    _ = ∑ z, ∑ a, W x a * W y a * (W z a * g W x z) / N^2 := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [q,div_eq_mul_inv,Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a, W x a * W y a * (∑ z, W z a * g W x z) / N^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [div_eq_mul_inv,Finset.sum_mul,mul_sum]
    _ = _ := by
      conv_rhs => rw [show g W x y = (∑ a, W x a * W y a) / N by rfl]
      simp only [div_eq_mul_inv,Finset.sum_mul,mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : W x a = 0
      · simp [h]
      have he := (dg W x a)
      rw [hd x a h] at he
      calc
        _ = W x a * W y a * (∑ i, W i a * g W x i) / N^2 := by
          simp only [div_eq_mul_inv,Finset.sum_mul,mul_sum]
        _ = _ := by rw [←he]; field_simp

theorem row_mass (d : ℝ) (hd : edgeRegular W d)
    (row : ∀ x, ∑ a, W x a = N) (x : n) :
    (∑ y, (g W x y)^2) = N*d := by
  have hn : N ≠ 0 := by positivity
  calc
    _ = ∑ y, ∑ a, W x a * (W y a * g W x y) / N := by
      apply Finset.sum_congr rfl
      intro y _
      rw [sq]
      calc
        g W x y * g W x y =
            ((∑ a, W x a * W y a) / N) * g W x y := rfl
        _ = _ := by
          simp only [div_eq_mul_inv,Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a, W x a * (∑ y, W y a * g W x y) / N := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => by
        simp only [div_eq_mul_inv,Finset.sum_mul,mul_sum]
    _ = ∑ a, W x a * d := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : W x a = 0
      · simp [h]
      rw [←dg,hd x a h]
      field_simp
    _ = _ := by rw [←Finset.sum_mul,row]
    
#print axioms transfer_trace
#print axioms block_stationary
#print axioms row_mass
end G12.Memory

