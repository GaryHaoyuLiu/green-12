import G12.MemoryProject

noncomputable section
namespace G12.Memory
open Matrix Finset
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem tr4rot {n₀ n₁ n₂ n₃ : Type*} [Fintype n₀] [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (a : Matrix n₀ n₁ ℝ) (b : Matrix n₁ n₂ ℝ) (c : Matrix n₂ n₃ ℝ) (d : Matrix n₃ n₀ ℝ) :
    (a*b*c*d).trace = (b*c*d*a).trace := by
  rw [trace_mul_comm (b*c*d) a]
  simp only [Matrix.mul_assoc]

theorem tr5rot {n₀ n₁ n₂ n₃ n₄ : Type*} [Fintype n₀] [Fintype n₁] [Fintype n₂] [Fintype n₃] [Fintype n₄]
    (a : Matrix n₀ n₁ ℝ) (b : Matrix n₁ n₂ ℝ) (c : Matrix n₂ n₃ ℝ) (d : Matrix n₃ n₄ ℝ) (e : Matrix n₄ n₀ ℝ) :
    (a*b*c*d*e).trace = (b*c*d*e*a).trace := by
  rw [trace_mul_comm (b*c*d*e) a]
  simp only [Matrix.mul_assoc]

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
private lemma tr_blocks (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    (fromBlocks A B C D).trace = A.trace+D.trace := by
  simp [Matrix.trace,Fintype.sum_sum_type]

set_option maxHeartbeats 1200000 in
theorem tr4_block (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    ((fromBlocks A B C D)^4).trace =
    (A*A*A*A).trace +
    4* (A*A*B*C).trace +
    4* (A*B*D*C).trace +
    2* (B*C*B*C).trace +
    4* (B*D*D*C).trace +
    (D*D*D*D).trace := by
  simp only [pow_succ, pow_zero, one_mul, fromBlocks_multiply, tr_blocks, Matrix.add_mul, Matrix.mul_add, trace_add, ←Matrix.mul_assoc]
  try rw [tr4rot A B C A]
  try rw [tr4rot B D C A]
  try rw [tr4rot D D C B]
  try rw [tr4rot B C A A]
  try rw [tr4rot D C A B]
  try rw [tr4rot D C B D]
  try rw [tr4rot C A A B]
  try rw [tr4rot C A B D]
  try rw [tr4rot C B C B]
  try rw [tr4rot C B D D]
  ring

#print axioms tr4_block

set_option maxHeartbeats 1200000 in
theorem tr5_block (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    ((fromBlocks A B C D)^5).trace =
    (A*A*A*A*A).trace +
    5* (A*A*A*B*C).trace +
    5* (A*A*B*D*C).trace +
    5* (A*B*C*B*C).trace +
    5* (A*B*D*D*C).trace +
    5* (B*C*B*D*C).trace +
    5* (B*D*D*D*C).trace +
    (D*D*D*D*D).trace := by
  simp only [pow_succ, pow_zero, one_mul, fromBlocks_multiply, tr_blocks, Matrix.add_mul, Matrix.mul_add, trace_add, ←Matrix.mul_assoc]
  try rw [tr5rot A A B C A]
  try rw [tr5rot A B D C A]
  try rw [tr5rot B C B C A]
  try rw [tr5rot B D D C A]
  try rw [tr5rot C B D C B]
  try rw [tr5rot D D D C B]
  try rw [tr5rot A B C A A]
  try rw [tr5rot B D C A A]
  try rw [tr5rot C B C A B]
  try rw [tr5rot B D C B C]
  try rw [tr5rot D D C A B]
  try rw [tr5rot D D C B D]
  try rw [tr5rot B C A A A]
  try rw [tr5rot D C A A B]
  try rw [tr5rot B C A B C]
  try rw [tr5rot D C B C B]
  try rw [tr5rot D C A B D]
  try rw [tr5rot D C B D D]
  try rw [tr5rot C A A A B]
  try rw [tr5rot C A A B D]
  try rw [tr5rot C A B C B]
  try rw [tr5rot C B C B D]
  try rw [tr5rot C A B D D]
  try rw [tr5rot C B D D D]
  ring

#print axioms tr5_block

end G12.Memory

