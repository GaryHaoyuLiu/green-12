import G12.Common

/- Fifth powers: exact noncommutative trace expansion (cyclic words),
pairing and scalar moment inequalities. The coefficient of tr(D^4 R)
is retained. No commutation of D and R is assumed. -/
noncomputable section
namespace G12.TraceMix
open Finset
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tr (A : Matrix ι ι ℂ) : ℝ := A.trace.re

omit [DecidableEq ι] in
theorem tr_add (A B : Matrix ι ι ℂ) : tr (A+B) = tr A + tr B := by
  simp [tr]

omit [DecidableEq ι] in
theorem rot (A B C D E : Matrix ι ι ℂ) :
    tr (A * B * C * D * E) = tr (B * C * D * E * A) := by
  unfold tr
  rw [Matrix.trace_mul_comm (B * C * D * E) A]
  simp only [mul_assoc]

set_option maxHeartbeats 800000 in
theorem expansion (D R : Matrix ι ι ℂ) :
    tr ((D+R)^5) = tr (D^5) + 5 * tr (D^4 * R)
    + 5 * tr (D^3 * R^2) + 5 * tr (D^2 * R * D * R)
    + 5 * tr (D^2 * R^3) + 5 * tr (D * R * D * R^2)
    + 5 * tr (D * R^4) + tr (R^5) := by
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, tr_add, ← mul_assoc]
  rw [rot D D D R D]
  rw [rot D D R D D]
  rw [rot D R D D D]
  rw [rot R D D D D]
  rw [rot D D R R D]
  rw [rot D R R D D]
  rw [rot R R D D D]
  rw [rot R D D D R]
  rw [rot D R D R D]
  rw [rot R D R D D]
  rw [rot D R D D R]
  rw [rot R D D R D]
  rw [rot D R R R D]
  rw [rot R R R D D]
  rw [rot R R D D R]
  rw [rot R D D R R]
  rw [rot R D R R D]
  rw [rot D R R D R]
  rw [rot R R D R D]
  rw [rot R D R D R]
  rw [rot R R R R D]
  rw [rot R R R D R]
  rw [rot R R D R R]
  rw [rot R D R R R]
  ring

#print axioms expansion

omit [DecidableEq ι] in
theorem pair_bound (r : ι → ℝ) (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) :
    (∑ i, ∑ j, r i ^ 2 * r j * w i j) ≤ ∑ i, ∑ j, |r i|^3 * w i j := by
  have h : ∀ (g : ι → ι → ℝ),
      (∑ i, ∑ j, g i j * w i j) = ∑ i, ∑ j, g j i * w i j := by
    intro g
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs i j]
  have e := h (fun i j => r i ^ 2 * r j)
  have e' := h (fun i _ => |r i|^3)
  have f : (∑ i, ∑ j, (r i ^ 2 * r j * w i j + r j ^ 2 * r i * w i j))
      ≤ ∑ i, ∑ j, (|r i|^3 * w i j + |r j|^3 * w i j) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hw i j)
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (r i)) (sq_nonneg (r j))
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (r j)) (sq_nonneg (r i))
    have h₃ := mul_nonneg (sq_nonneg (|r i| - |r j|)) (add_nonneg (abs_nonneg (r i)) (abs_nonneg (r j)))
    rw [← sq_abs (r j)] at h₁
    rw [← sq_abs (r i)] at h₂
    rw [← sq_abs (r i), ← sq_abs (r j)]
    linarith
  simp only [sum_add_distrib] at f
  linarith

omit [DecidableEq ι] in
theorem moment (p r : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hp1 : ∑ i, p i = 1) :
    (∑ i, p i * r i)^3 ≤ (∑ i, p i * r i) * (∑ i, p i * (r i)^2) ∧
    (∑ i, p i * r i) * (∑ i, p i * (r i)^2) ≤ ∑ i, p i * (r i)^3 := by
  let a := ∑ i, p i * r i
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg (hp i) (hr i)
  have h2 : 0 ≤ ∑ i, (p i * r i^2 - 2*a * (p i * r i) + a^2 * p i) := by
    apply sum_nonneg
    intro i _
    convert mul_nonneg (hp i) (sq_nonneg (r i - a)) using 1
    ring
  have h3 : 0 ≤ ∑ i, (p i * r i^3 - a * (p i * r i^2) - a^2 * (p i * r i) + a^3 * p i) := by
    apply sum_nonneg
    intro i _
    convert mul_nonneg (hp i) (mul_nonneg (sq_nonneg (r i - a)) (add_nonneg (hr i) ha)) using 1
    ring
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1] at h2 h3
  constructor
  · have hm := mul_nonneg ha h2
    unfold a at hm
    linarith
  · unfold a at h3
    linarith

#print axioms pair_bound
#print axioms moment

open Matrix
open scoped ComplexConjugate

def diagR (r : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (r i : ℂ))

omit [Fintype ι] [DecidableEq ι] in
lemma herm_mul (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (i j : ι) :
    A i j * A j i = (‖A i j‖^2 : ℝ) := by
  rw [← hA.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem diagonal_pair (r : ι → ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    tr (diagR r ^ 2 * A * diagR r * A) =
    ∑ i, ∑ j, r i ^ 2 * r j * ‖A i j‖ ^ 2 := by
  unfold tr diagR
  rw [Matrix.trace, Complex.re_sum, diagonal_pow]
  apply sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_diagonal, diagonal_mul, Pi.pow_apply]
  rw [show ((r i : ℂ)^2 * A i j * r j * A j i) = (r i : ℂ)^2 * r j * (A i j * A j i) by ring,
      herm_mul A hA]
  norm_cast

theorem diagonal_moment (r : ι → ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    tr (diagR r ^ 3 * A^2) = ∑ i, ∑ j, r i ^ 3 * ‖A i j‖ ^ 2 := by
  unfold tr diagR
  rw [Matrix.trace, Complex.re_sum, diagonal_pow]
  apply sum_congr rfl
  intro i _
  rw [diag_apply, diagonal_mul, Pi.pow_apply, sq A, Matrix.mul_apply, mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [herm_mul A hA]
  norm_cast

theorem diagonal_pair_le (r : ι → ℝ) (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    tr (diagR r ^ 2 * A * diagR r * A) ≤ tr (diagR (fun i => |r i|)^3 * A^2) := by
  rw [diagonal_pair r A hA, diagonal_moment _ A hA]
  refine pair_bound r (fun i j => ‖A i j‖^2) (fun i j => sq_nonneg _) ?_
  intro i j
  dsimp only
  rw [← hA.apply j i, norm_star]

#print axioms diagonal_pair_le

omit [DecidableEq ι] in
def basis (U A : Matrix ι ι ℂ) := Uᴴ * A * U

lemma basis_tr (U A : Matrix ι ι ℂ) (h : U * Uᴴ = 1) : tr (basis U A) = tr A := by
  unfold tr basis
  rw [trace_mul_comm _ U, ← mul_assoc, h, one_mul]

lemma basis_mul (U A B : Matrix ι ι ℂ) (h : U * Uᴴ = 1) :
    basis U (A * B) = basis U A * basis U B := by
  unfold basis
  rw [mul_assoc (Uᴴ * A), ← mul_assoc U, ← mul_assoc U, h, one_mul]
  simp only [mul_assoc]

lemma basis_pow (U A : Matrix ι ι ℂ) (h : U * Uᴴ = 1) (h' : Uᴴ * U = 1) (n : ℕ) :
    basis U (A ^ n) = (basis U A)^n := by
  induction n with
  | zero => simp [basis, h']
  | succ n ih => rw [pow_succ, basis_mul _ _ _ h, ih, pow_succ]

lemma basis_diagonal_pow (U : Matrix ι ι ℂ) (d : ι → ℝ) (n : ℕ) (j : ι) :
    basis U (diagR d ^ n) j j = ((∑ i, ‖U i j‖^2 * d i ^ n : ℝ) : ℂ) := by
  unfold basis diagR
  rw [diagonal_pow, Matrix.mul_apply, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_diagonal, conjTranspose_apply, Pi.pow_apply, Complex.star_def,
    show (conj (U i j) * (d i : ℂ)^n * U i j) =
      U i j * conj (U i j) * (d i : ℂ)^n by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma col_sq (U : Matrix ι ι ℂ) (h' : Uᴴ * U = 1) (j : ι) : ∑ i, ‖U i j‖^2 = 1 := by
  have h := basis_diagonal_pow U (fun _ => 1) 0 j
  simp [basis,h'] at h
  exact_mod_cast h.symm

omit [DecidableEq ι] in
lemma basis_herm (U D : Matrix ι ι ℂ) (hD : D.IsHermitian) : (basis U D).IsHermitian := by
  unfold basis IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, hD.eq, conjTranspose_conjTranspose, mul_assoc]

omit [Fintype ι] in
lemma herm_diagR (d : ι → ℝ) : (diagR d).IsHermitian := by
  unfold IsHermitian diagR
  simp

lemma basis_word (U : Matrix ι ι ℂ) (d r : ι → ℝ) (m n : ℕ) (h : U * Uᴴ = 1)
    (h' : Uᴴ * U = 1) :
    tr ((basis U (diagR d))^m * diagR r ^ n) =
    ∑ j, (∑ i, ‖U i j‖^2 * d i ^ m) * r j ^ n := by
  rw [← basis_pow _ _ h h']
  unfold tr
  rw [Matrix.trace, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [diag_apply, show diagR r = diagonal (fun i => (r i : ℂ)) from rfl]
  rw [diagonal_pow (fun i => (r i : ℂ)), mul_diagonal, Pi.pow_apply, basis_diagonal_pow]
  norm_cast
#print axioms basis_word

open scoped ComplexOrder

theorem eigen_basis (R : Matrix ι ι ℂ) (hR : R.IsHermitian) :
    ∃ (U : Matrix ι ι ℂ) (r : ι → ℝ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ basis U R = diagR r := by
  let U : Matrix ι ι ℂ := hR.eigenvectorUnitary.val
  have h : U * Uᴴ = 1 := hR.eigenvectorUnitary.property.2
  have h' : Uᴴ * U = 1 := hR.eigenvectorUnitary.property.1
  refine ⟨U, hR.eigenvalues, h, h', ?_⟩
  have hs : R = U * diagR hR.eigenvalues * Uᴴ := by
    have hs := hR.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal] at hs
    exact hs
  unfold basis
  conv_lhs => rw [hs]
  rw [← mul_assoc Uᴴ, ← mul_assoc, h', one_mul, mul_assoc, h', mul_one]

lemma loewner_scalar (U R : Matrix ι ι ℂ) (r d : ι → ℝ) (k : ℝ)
    (h : basis U R = diagR r)
    (hl : (k • diagR d + R).PosSemidef) (hu : (k • diagR d - R).PosSemidef)
    (j : ι) : |r j| ≤ k * ∑ i, ‖U i j‖^2 * d i := by
  have h₁ := @Matrix.PosSemidef.diag_nonneg _ _ _ _ _ _ (hl.conjTranspose_mul_mul_same U) j
  have h₂ := @Matrix.PosSemidef.diag_nonneg _ _ _ _ _ _ (hu.conjTranspose_mul_mul_same U) j
  have e := basis_diagonal_pow U d 1 j
  simp only [pow_one] at e
  unfold basis at e h
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h, add_apply,
      smul_apply, e, Complex.real_smul, Complex.nonneg_iff] at h₁
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h, sub_apply,
      smul_apply, e, Complex.real_smul, Complex.nonneg_iff] at h₂
  simp only [diagR, diagonal_apply_eq, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, Complex.ofReal_re] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith
#print axioms loewner_scalar

lemma scalar_words (a b c r k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (hr : |r| ≤ k*a)
    (hm : a^3 ≤ a*b ∧ a*b ≤ c) :
    b * r ^ 3 ≤ k * (c * r^2) ∧ b * |r|^3 ≤ k * (c * r^2) ∧
    a * r^4 ≤ k^2 * (c*r^2) ∧ r^5 ≤ k^3 * (c*r^2) := by
  have h1 := mul_le_mul_of_nonneg_left hr (mul_nonneg hb (sq_nonneg r))
  have h2 := mul_le_mul_of_nonneg_left hm.2 (mul_nonneg hk (sq_nonneg r))
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hr 2)
    (mul_nonneg ha (sq_nonneg r))
  have h4 := mul_le_mul_of_nonneg_left (hm.1.trans hm.2) (mul_nonneg (sq_nonneg k) (sq_nonneg r))
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hr 3) (sq_nonneg r)
  have h6 := mul_le_mul_of_nonneg_left (hm.1.trans hm.2) (show 0 ≤ k^3*r^2 by positivity)
  have h7 := mul_le_mul_of_nonneg_left (le_abs_self r) (mul_nonneg hb (sq_nonneg r))
  have h8 := mul_le_mul_of_nonneg_left (le_abs_self r) (show 0 ≤ r^4 by positivity)
  rw [sq_abs] at h3
  rw [pow_succ |r| 2, sq_abs] at h5 ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

#print axioms scalar_words

set_option maxHeartbeats 800000 in
theorem higher (R : Matrix ι ι ℂ) (d : ι → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hd : ∀ i, 0 ≤ d i) (hR : R.IsHermitian)
    (hl : (k • diagR d + R).PosSemidef) (hu : (k • diagR d - R).PosSemidef) :
    tr (diagR d ^ 2 * R^3) ≤ k * tr (diagR d ^ 3 * R^2) ∧
    tr (diagR d * R * diagR d * R^2) ≤ k * tr (diagR d ^ 3 * R^2) ∧
    tr (diagR d * R^4) ≤ k^2 * tr (diagR d ^ 3 * R^2) ∧
    tr (R^5) ≤ k^3 * tr (diagR d ^ 3 * R^2) := by
  obtain ⟨U,r,h,h',he⟩ := eigen_basis R hR
  have e (m n : ℕ) :
      tr (diagR d ^ m * R^n) = ∑ j, (∑ i, ‖U i j‖^2 * d i ^ m) * r j ^ n := by
    rw [← basis_tr U _ h, basis_mul _ _ _ h, basis_pow _ _ h h', basis_pow _ _ h h', he,
        basis_word _ _ _ _ _ h h']
  have b : tr (diagR d * R * diagR d * R^2) ≤ ∑ j, (∑ i, ‖U i j‖^2 * d i ^ 2) * |r j| ^ 3 := by
    rw [show tr (diagR d * R * diagR d * R^2) = tr (R^2 * (diagR d * R * diagR d))
          from congrArg Complex.re (trace_mul_comm _ _), ← basis_tr U _ h,
        basis_mul _ _ _ h, basis_pow _ _ h h', basis_mul _ _ _ h, basis_mul _ _ _ h, he]
    simp only [← mul_assoc]
    apply le_trans (diagonal_pair_le _ _ (basis_herm _ _ (herm_diagR d)))
    rw [show tr (diagR (fun i => |r i|)^3 * basis U (diagR d)^2) =
          tr (basis U (diagR d)^2 * diagR (fun i => |r i|)^3)
          from congrArg Complex.re (trace_mul_comm _ _)]
    exact (basis_word U d (fun i => |r i|) 2 3 h h').le
  have e4 := e 1 4
  have e5 := e 0 5
  simp only [pow_one] at e4
  simp only [pow_zero, one_mul, mul_one, col_sq U h'] at e5
  have E (j : ι) := scalar_words (∑ i, ‖U i j‖^2 * d i)
      (∑ i, ‖U i j‖^2 * d i^2) (∑ i, ‖U i j‖^2 * d i^3) (r j) k
      (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hd i))
      (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hk (loewner_scalar U R r d k he hl hu j)
      (moment (fun i => ‖U i j‖^2) d (fun i => sq_nonneg _) hd (col_sq U h' j))
  rw [e 2 3, e 3 2, e4, e5, mul_sum, mul_sum, mul_sum]
  exact ⟨sum_le_sum fun j _ => (E j).1, b.trans (sum_le_sum fun j _ => (E j).2.1),
    sum_le_sum fun j _ => (E j).2.2.1, sum_le_sum fun j _ => (E j).2.2.2⟩

#print axioms higher

lemma single (R : Matrix ι ι ℂ) (d : ι → ℝ) (t : ℝ)
    (he : ∀ i, (R i i).re ≤ t * d i) :
    tr (diagR d ^ 4 * R) ≤ t * tr (diagR d ^ 5) := by
  unfold tr diagR
  rw [diagonal_pow, diagonal_pow, Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum,
      mul_sum]
  apply sum_le_sum
  intro i _
  rw [diag_apply, diag_apply, diagonal_mul, diagonal_apply_eq, Pi.pow_apply, Pi.pow_apply,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_ofReal_mul]
  convert mul_le_mul_of_nonneg_left (he i) (show 0 ≤ d i ^ 4 by positivity) using 1
  ring

theorem upper (R : Matrix ι ι ℂ) (d : ι → ℝ) (t k : ℝ) (hk : 0 ≤ k)
    (hd : ∀ i, 0 ≤ d i) (hR : R.IsHermitian)
    (he : ∀ i, (R i i).re ≤ t * d i)
    (hl : (k • diagR d + R).PosSemidef) (hu : (k • diagR d - R).PosSemidef) :
    tr ((diagR d + R)^5) ≤ (1 + 5*t) * tr (diagR d ^ 5) +
    (10 + 10*k + 5*k^2 + k^3) * tr (diagR d ^ 3 * R ^ 2) := by
  have e₂ := diagonal_pair_le d R hR
  rw [show (fun i => |d i|) = d from funext (fun i => abs_of_nonneg (hd i))] at e₂
  have e₁ := single R d t he
  obtain ⟨e₃, e₄, e₅, e₆⟩ := higher R d k hk hd hR hl hu
  rw [expansion]
  linarith only [e₁,e₂,e₃,e₄,e₅,e₆]

theorem seventh (R : Matrix ι ι ℂ) (d : ι → ℝ) (t : ℝ)
    (hd : ∀ i, 0 ≤ d i) (hR : R.IsHermitian)
    (he : ∀ i, (R i i).re ≤ t * d i)
    (hl : ((6:ℝ) • diagR d + R).PosSemidef) (hu : ((6:ℝ) • diagR d - R).PosSemidef) :
    tr ((diagR d + R)^5) ≤ (1 + 5*t) * tr (diagR d ^ 5) +
    466 * tr (diagR d ^ 3 * R ^ 2) := by
  have E := upper R d t 6 (by norm_num) hd hR he hl hu
  norm_num at E
  exact E

#print axioms upper
#print axioms seventh
end G12.TraceMix

