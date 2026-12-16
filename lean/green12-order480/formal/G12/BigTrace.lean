import G12.Rect
import G12.Swap
import G12.Large
noncomputable section
namespace G12.Rect
open Matrix Finset

section Expansion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def testOp (T D : Matrix ι ι ℝ) := T^2 - (1/6:ℝ) • (D*T)

omit [DecidableEq ι] in
lemma rotate5 (A B C D E : Matrix ι ι ℝ) :
    (A*B*C*D*E).trace = (B*C*D*E*A).trace := by
  rw [Matrix.trace_mul_comm (B*C*D*E) A]
  simp only [mul_assoc]

set_option maxHeartbeats 900000 in
theorem trace_test (T D : Matrix ι ι ℝ) (hT : T.IsHermitian) (hD : D.IsHermitian) :
    ((testOp T D)ᴴ * (T+(1/3:ℝ) • D) * testOp T D).trace =
    (T^5).trace + (D*T*D*T^2).trace/36 - (D^2*T^3).trace/9 + (D^3*T^2).trace/108 := by
  simp only [testOp, pow_succ,pow_zero,one_mul,conjTranspose_sub,conjTranspose_smul,
    star_trivial,conjTranspose_mul,hT.eq,hD.eq,sub_mul,mul_sub,add_mul,mul_add,
    Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,smul_eq_mul,← mul_assoc]
  rw [rotate5 T T T D T,rotate5 T T D T T,rotate5 T D T T T]
  rw [rotate5 T T D D T,rotate5 T D D T T]
  rw [rotate5 T D T D T,rotate5 T D D D T]
  ring

lemma mixedTrace (T : Matrix ι ι ℝ) (d : ι → ℝ) (hn : ∀ i j, 0 ≤ T i j) :
    ((diagonal d)*T*(diagonal d)*T^2).trace ≤ ((diagonal d)^2*T^3).trace := by
  have h2 : ∀ i j, 0 ≤ (T^2) i j := by
    intro i j
    rw [sq,Matrix.mul_apply]
    exact sum_nonneg (fun k _ => mul_nonneg (hn i k) (hn k j))
  let D := diagonal d
  have h : 2*(D*T*D*T^2).trace ≤ (D^2*(T*T^2)).trace + (T*D^2*T^2).trace := by
    rw [← mul_assoc (D^2)]
    simp only [D,Matrix.trace, diag_apply,Finset.mul_sum, ←Finset.sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_pow,Pi.pow_apply]
    nlinarith only [mul_nonneg (sq_nonneg (d i-d j)) (mul_nonneg (hn i j) (h2 j i))]
  rw [mul_assoc T, Matrix.trace_mul_comm T, mul_assoc (D^2) (T^2) T, ←pow_succ, ←pow_succ'] at h
  change (D*T*D*T^2).trace ≤ (D^2*T^3).trace
  linarith only [h]

omit [DecidableEq ι] in
lemma trace_unit (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (x : ι → ℝ) (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (A *ᵥ x) ≤ A.trace := by
  classical
  let J := vecMulVec x x
  have hJ : Jᴴ=J := by
    ext i j
    simp [J,vecMulVec,mul_comm]
  have hJJ : J*J=J := by rw [show J = vecMulVec x x from rfl,vecMulVec_mul_vecMulVec,hx,one_smul]
  have h := (hA.conjTranspose_mul_mul_same (1-J)).trace_nonneg
  rw [conjTranspose_sub,conjTranspose_one,hJ,sub_mul,one_mul,mul_sub,mul_one,
      sub_mul,trace_sub,trace_sub,trace_sub,Matrix.trace_mul_cycle J A J,hJJ,
      Matrix.trace_mul_comm J A] at h
  rw [show J=vecMulVec x x from rfl,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at h
  linarith only [h]

omit [DecidableEq ι] in
lemma realSwitch (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᴴ *ᵥ y) := by
  rw [dotProduct_mulVec,← show star x = x by simp, ← star_mulVec]
  simp

omit [DecidableEq ι] in
theorem quad_test (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (x y : ι → ℝ) (c : ℝ) :
    2*c*((A *ᵥ x) ⬝ᵥ y) - c^2 * ((A *ᵥ x) ⬝ᵥ x) ≤ y ⬝ᵥ (A *ᵥ y) := by
  have h := hA.dotProduct_mulVec_nonneg (y - c • x)
  have hs : star (y-c • x) = y-c • x := by simp
  rw [hs,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm y (A *ᵥ x), ←hA.isHermitian.eq,←realSwitch A x y] at h
  rw [dotProduct_comm _ x]
  rw [hA.isHermitian.eq] at h
  linarith only [h]

lemma test_quad (T D : Matrix ι ι ℝ) (x z : ι → ℝ)
    (hx : x ⬝ᵥ x = 1) (ht : T *ᵥ x = z) (hd : D *ᵥ x = z)
    (hs : (T + (1/3:ℝ) • D).PosSemidef) (y m₂ m₃ : ℝ)
    (hy : z ⬝ᵥ x = y) (hm₂ : z ⬝ᵥ z = m₂) (hm₃ : z ⬝ᵥ (D *ᵥ z) = m₃) :
    25*y^5/27+20*y^2/9*(8*y*(m₂-y^2)/3-(m₃-y^3)/2) ≤
    ((testOp T D)ᴴ*(T + (1/3:ℝ) • D)*testOp T D).trace := by
  let S := T + (1/3:ℝ) • D
  let P := testOp T D
  have hsx : S *ᵥ x = (4/3:ℝ) • z := by
    unfold S
    rw [add_mulVec,smul_mulVec,ht,hd]
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hzz := quad_test S hs x z y
  rw [hsx,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,hy,hm₂] at hzz
  have hzz' : z ⬝ᵥ (S *ᵥ z) = z ⬝ᵥ (T *ᵥ z) + m₃/3 := by
    unfold S
    rw [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,hm₃,smul_eq_mul]
    ring
  rw [hzz'] at hzz
  have HP := trace_unit _ (hs.conjTranspose_mul_mul_same P) x hx
  rw [←mulVec_mulVec,←mulVec_mulVec,←realSwitch P x] at HP
  have hPX := quad_test S hs x (P *ᵥ x) (5*y^2/6)
  have hPz : z ⬝ᵥ (P *ᵥ x) = z ⬝ᵥ (T *ᵥ z) - m₃/6 := by
    unfold P testOp
    rw [sq,sub_mulVec,smul_mulVec,←mulVec_mulVec,←mulVec_mulVec,ht,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,hm₃]
    ring
  rw [hsx,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,hPz,hy] at hPX
  refine le_trans ?_ (le_trans hPX HP)
  nlinarith only [mul_le_mul_of_nonneg_left hzz (sq_nonneg y)]

end Expansion
variable {n : Type*} [Fintype n] (W : n → n → ℝ)
def mom (j : ℕ) := ∑ i, mass W i * (deg W i)^j
def root : n × n → ℝ := fun i => √(mass W i)
def rooted : n × n → ℝ := fun i => root W i * deg W i
theorem totalMass [Nonempty n] (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ)) :
    ∑ i, mass W i = 1 := by
  have hn : (0:ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  simp only [mass,Fintype.sum_prod_type,←sum_div,row,sum_const,card_univ,nsmul_eq_mul]
  rw [←sq,div_self (by positivity)]

theorem root_unit [Nonempty n] (hw : ∀ a b, 0 ≤ W a b)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ)) :
    root W ⬝ᵥ root W = 1 := by
  simp only [root,dotProduct,Real.mul_self_sqrt (mass_nonneg W hw _)]
  exact totalMass W row

theorem moments (hw : ∀ a b, 0 ≤ W a b) :
    rooted W ⬝ᵥ root W = mom W 1 ∧ rooted W ⬝ᵥ rooted W = mom W 2 := by
  constructor <;> apply sum_congr rfl <;> intro i _ <;> unfold rooted root <;>
    (conv_rhs => rw [← Real.sq_sqrt (mass_nonneg W hw i)]) <;> ring

theorem root_op (hw : ∀ a b, 0 ≤ W a b) : op W *ᵥ root W = rooted W := by
  ext i
  simp only [mulVec,op,of_apply,dotProduct,rooted,root,deg,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show √(mass W i) * √(mass W j) * kern W i j * √(mass W j) =
    √(mass W i) * (kern W i j * (√(mass W j))^2) by ring,Real.sq_sqrt (mass_nonneg W hw _)]

variable [DecidableEq n]
theorem root_diag : diagonal (deg W) *ᵥ root W = rooted W := by
  ext i
  simp [mulVec_diagonal, rooted, mul_comm]

theorem moment3 (hw : ∀ a b, 0 ≤ W a b) :
    rooted W ⬝ᵥ (diagonal (deg W) *ᵥ rooted W) = mom W 3 := by
  apply sum_congr rfl
  intro i _
  simp only [rooted,root,mulVec_diagonal]
  rw [show √(mass W i)*deg W i*(deg W i*(√(mass W i)*deg W i)) =
      (√(mass W i))^2*(deg W i)^3 by ring,Real.sq_sqrt (mass_nonneg W hw _)]

omit [DecidableEq n] in
theorem op_nonneg (hw : ∀ a b, 0 ≤ W a b) (i j : n × n) : 0 ≤ op W i j :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (kern_nonneg W hw i j)

theorem square_upper (hw : ∀ a b, 0 ≤ W a b) (hub : ∀ a b, W a b ≤ 7) (i : n × n) :
    (op W ^ 2) i i ≤ 49*mass W i*deg W i := by
  rw [sq,Matrix.mul_apply]
  simp only [op,of_apply,deg,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hk : kern W i j ≤ 49 := by
    norm_num [kern] at *
    exact (mul_le_mul (hub i.1 j.2) (hub j.1 i.2) (hw _ _) (by norm_num)).trans (by norm_num)
  rw [show kern W j i = kern W i j from mul_comm _ _]
  calc
    _ = (√(mass W i))^2 * (√(mass W j))^2 * (kern W i j)^2 := by ring
    _ ≤ _ := by
      rw [Real.sq_sqrt (mass_nonneg W hw _),Real.sq_sqrt (mass_nonneg W hw _)]
      nlinarith only [mul_le_mul_of_nonneg_left hk
        (mul_nonneg (mul_nonneg (mass_nonneg W hw i) (mass_nonneg W hw j)) (kern_nonneg W hw i j))]

theorem tr_upper (hw : ∀ a b, 0 ≤ W a b) (hub : ∀ a b, W a b ≤ 7) :
    ((diagonal (deg W))^3*(op W)^2).trace ≤ 49*mom W 4 := by
  simp only [Matrix.trace,diag_apply,Matrix.diagonal_pow,Matrix.diagonal_mul,Pi.pow_apply,mom,mul_sum]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [mul_le_mul_of_nonneg_left (square_upper W hw hub i)
    (pow_nonneg (deg_nonneg W hw i) 3)]

variable [Nonempty n]
theorem tr_lower (hw : ∀ a b, 0 ≤ W a b)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ)) :
    mom W 6 ≤ ((diagonal (deg W))^2*(op W)^3).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.diagonal_pow,Matrix.diagonal_mul,Pi.pow_apply,mom]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [mul_le_mul_of_nonneg_left (localC4 W hw row col i) (sq_nonneg (deg W i))]

theorem tr_bound (hw : ∀ a b, 0 ≤ W a b) (hub : ∀ a b, W a b ≤ 7)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ)) :
    25*(mom W 1)^5/27+20*(mom W 1)^2/9*(8*(mom W 1)*(mom W 2-(mom W 1)^2)/3 -
      (mom W 3-(mom W 1)^3)/2) + mom W 6/12 -49*mom W 4/108 ≤ (op W ^5).trace := by
  have hd : (diagonal (deg W)).IsHermitian := by simp [IsHermitian]
  have h := test_quad (op W) (diagonal (deg W)) (root W) (rooted W)
    (root_unit W hw row) (root_op W hw) (root_diag W) (S_psd W hw)
    _ _ _ (moments W hw).1 (moments W hw).2 (moment3 W hw)
  rw [trace_test _ _ (op_herm W) hd] at h
  linarith only [h, mixedTrace (op W) (deg W) (op_nonneg W hw),tr_lower W hw row col,tr_upper W hw hub]

theorem tr_large (hw : ∀ a b, 0 ≤ W a b) (hub : ∀ a b, W a b ≤ 7)
    (row : ∀ a, ∑ b, W a b = (Fintype.card n : ℝ))
    (col : ∀ b, ∑ a, W a b = (Fintype.card n : ℝ))
    (hy : 221/200 ≤ mom W 1) : 1 < (op W ^5).trace :=
  Large.large (mass W) (deg W) (mom W 1) _ (mass_nonneg W hw) (deg_nonneg W hw)
    (totalMass W row) (by simp [mom]) hy (tr_bound W hw hub row col)
end G12.Rect
#print axioms G12.Rect.tr_large
