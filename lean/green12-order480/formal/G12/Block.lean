import G12.Words
open Matrix Unitary
open scoped ComplexOrder ComplexConjugate Matrix

namespace G12.Block
variable {n m : Type*} [Fintype n] [Fintype m]

omit [Fintype n] in
lemma rows (X : Matrix n m ℂ) (i : n) : 
    (X * Xᴴ) i i = (↑(∑ j, Complex.normSq (X i j)) : ℂ) := by
  simp [Matrix.mul_apply, Complex.mul_conj]

omit [Fintype m] in
lemma cols (X : Matrix n m ℂ) (j : m) : 
    (Xᴴ * X) j j = (↑(∑ i, Complex.normSq (X i j)) : ℂ) := by
  simpa using rows Xᴴ j

omit [Fintype n] in
lemma rsq (X : Matrix n m ℂ) (i : n) (j : m) :
    Complex.normSq (X i j) ≤ ((X * Xᴴ) i i).re := by
  rw [rows, Complex.ofReal_re]
  exact Finset.single_le_sum (f := fun k => Complex.normSq (X i k))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)

variable [DecidableEq n]

omit [Fintype n] in
lemma rd_star (a : n → ℝ) : (rd a)ᴴ = rd a := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [rd]
  · simp [rd, h, Ne.symm h]

lemma gram_scaled (X : Matrix n m ℂ) (d : n → ℝ) (h : X * Xᴴ = rd (fun i => (d i)^2)) :
    let Z := rd (fun i => (d i)⁻¹) * X
    Z * Zᴴ = rd (fun i => if d i = 0 then 0 else 1) := by
  dsimp only
  rw [conjTranspose_mul, rd_star, Matrix.mul_assoc, ← Matrix.mul_assoc X, h, rd_mul, rd_mul]
  congr 1
  funext i
  by_cases e : d i = 0
  · simp [e]
  · simp [e]
    field_simp

lemma isometry (X : Matrix n m ℂ) (d : n → ℝ) (h : X * Xᴴ = rd (fun i => (d i)^2)) :
    let Z := rd (fun i => (d i)⁻¹) * X
    (Z * Zᴴ) * Z = Z := by
  dsimp only
  rw [gram_scaled X d h, ← Matrix.mul_assoc, rd_mul]
  congr 2
  funext i
  by_cases e : d i = 0 <;> simp [e]

lemma coupling (X : Matrix n m ℂ) (d : n → ℝ) (h : X * Xᴴ = rd (fun i => (d i)^2)) :
    ∃ w : n → m → ℝ, (∀ i j, 0 ≤ w i j) ∧ (∀ i, (∑ j, w i j) ≤ 1) ∧ 
      (∀ j, (∑ i, w i j) ≤ 1) ∧ (∀ i j, Complex.normSq (X i j) = w i j * d i ^ 2) := by
  let Z := rd (fun i => (d i)⁻¹) * X
  refine ⟨fun i j => Complex.normSq (Z i j), fun _ _ => Complex.normSq_nonneg _, ?_, ?_, ?_⟩
  · intro i
    have hu : Z * Zᴴ = rd (fun i => if d i = 0 then 0 else 1) := gram_scaled X d h
    have eq := congrArg (fun A : Matrix n n ℂ => (A i i).re) hu
    simp only [rows, Complex.ofReal_re, rd, diagonal_apply_eq] at eq
    rw [eq]
    split <;> norm_num
  · intro j
    have hp : (Zᴴ * Z) * (Zᴴ * Z)ᴴ = Zᴴ * Z := by
      have he : Z * Zᴴ * Z = Z := isometry X d h
      rw [conjTranspose_mul Zᴴ Z, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Z, he]
    have hb := rsq (Zᴴ * Z) j j
    rw [hp, cols] at hb
    simp [Complex.normSq_apply] at hb ⊢
    nlinarith
  · intro i j
    by_cases e : d i = 0
    · have hx := rsq X i j
      rw [h, rd, diagonal_apply_eq] at hx
      simp [e] at hx
      rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact le_antisymm hx (Complex.normSq_nonneg _)
    · simp only [Z, rd, diagonal_mul, map_mul, Complex.normSq_ofReal]
      field_simp



lemma young32 {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) :
    5*u^3*d^2 ≤ 3*u^5 + 2*d^5 := by
  nlinarith only [mul_nonneg (sq_nonneg (u-d)) 
    (show 0 ≤ 2*d^3 + 4*d^2*u + 6*d*u^2 + 3*u^3 by positivity)]

lemma young212 {u v d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    5*u^2*v*d^2 ≤ 2*u^5 + v^5 + 2*d^5 := by
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (u-v)) 
    (show 0 ≤ 2*u+v by positivity)) (sq_nonneg d), young32 hu hd, young32 hv hd]

noncomputable def Y (a b c : ℝ) := 3*a^3*b^2 + 2*a^2*c*b^2 + c^2*a*b^2 + a*b^4
noncomputable def Z (a b c : ℝ) := 
  2*(a^3+c^3+a^2*c+c^2*a)*b^2 + 4*(a+c)*b^4

set_option maxHeartbeats 1000000 in
lemma youngF {a b c u v d : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    5 * (F (a*u) (c*v) (b*d) * (b*d)^2) ≤ 
      Y a b c * u^5 + Y c b a * v^5 + Z a b c * d^5 := by
  unfold Y Z F
  linarith only [
    mul_le_mul_of_nonneg_left (young32 hu hd) (show 0 ≤ a^3*b^2 by positivity),
    mul_le_mul_of_nonneg_left (young32 hv hd) (show 0 ≤ c^3*b^2 by positivity),
    mul_le_mul_of_nonneg_left (young212 hu hv hd) (show 0 ≤ a^2*c*b^2 by positivity),
    mul_le_mul_of_nonneg_left (young212 hv hu hd) (show 0 ≤ c^2*a*b^2 by positivity),
    mul_le_mul_of_nonneg_left (G12.Spectral.tangent5 hd hu) (show 0 ≤ a*b^4 by positivity),
    mul_le_mul_of_nonneg_left (G12.Spectral.tangent5 hd hv) (show 0 ≤ c*b^4 by positivity)]

omit [DecidableEq n] in
lemma normalized (u : n → ℝ) (a : ℝ) (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a)
    (h : (∑ i, u i ^ 5) ≤ a ^ 5) :
    ∃ u' : n → ℝ, (∀ i, 0 ≤ u' i) ∧ (∑ i, u' i ^ 5) ≤ 1 ∧ (∀ i, u i = a * u' i) := by
  rcases ha.eq_or_lt with he|he
  · subst a
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
    intro i
    have hi := (Finset.single_le_sum (f := fun i => u i ^ 5)
      (fun j _ => pow_nonneg (hu j) 5) (Finset.mem_univ i)).trans h
    rw [zero_mul]
    exact le_antisymm ((show Odd 5 from ⟨2, rfl⟩).strictMono_pow.le_iff_le.mp hi) (hu i)
  · refine ⟨fun i => u i / a, fun i => div_nonneg (hu i) ha, ?_, fun i => ?_⟩
    · simp only [div_pow, ← Finset.sum_div]
      exact (div_le_one (by positivity : 0 < a^5)).mpr h
    · field_simp

omit [DecidableEq n] in
lemma subprob (w : n → m → ℝ) (_hw : ∀ i j, 0 ≤ w i j) (hw1 : ∀ i, (∑ j, w i j) ≤ 1)
    (u : n → ℝ) (hu : ∀ i, 0 ≤ u i) (hu1 : (∑ i, u i ^ 5) ≤ 1)
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ i, ∑ j, w i j * (a * u i ^ 5)) ≤ a := by
  simp only [← Finset.sum_mul]
  calc
    _ ≤ ∑ i, a * u i ^ 5 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa using mul_le_mul_of_nonneg_right (hw1 i) (mul_nonneg ha (pow_nonneg (hu i) 5))
    _ ≤ a := by
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left hu1 ha

omit [DecidableEq n] in
lemma sum_Young (u d : n → ℝ) (v : m → ℝ) (w : n → m → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, (∑ j, w i j) ≤ 1) (hc : ∀ j, (∑ i, w i j) ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (hd : ∀ i, 0 ≤ d i) (hv : ∀ j, 0 ≤ v j)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ c)
    (hua : (∑ i, u i ^ 5) ≤ a ^ 5) (hdb : (∑ i, d i ^ 5) ≤ b ^ 5)
    (hvc : (∑ j, v j ^ 5) ≤ c ^ 5) :
    5 * (∑ i, ∑ j, F (u i) (v j) (d i) * (w i j * d i ^ 2)) ≤ 
      5 * b^2 * (a+c) * (a^2+c^2+b^2) := by
  obtain ⟨u', hu', hua', eu⟩ := normalized u a hu ha hua
  obtain ⟨d', hd', hdb', ed⟩ := normalized d b hd hb hdb
  obtain ⟨v', hv', hvc', ev⟩ := normalized v c hv hg hvc
  have h1 := subprob w hw hr u' hu' hua' (Y a b c) (by unfold Y; positivity)
  have h2 := subprob (fun j i => w i j) (fun j i => hw i j) hc v' hv' hvc'
    (Y c b a) (by unfold Y; positivity)
  have h3 := subprob w hw hr d' hd' hdb' (Z a b c) (by unfold Z; positivity)
  rw [Finset.sum_comm] at h2
  have hm := add_le_add (add_le_add h1 h2) h3
  rw [show Y a b c + Y c b a + Z a b c = 5 * b^2 * (a+c) * (a^2+c^2+b^2) by
      unfold Y Z; ring] at hm
  refine le_trans ?_ hm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [eu i, ev j, ed i]
  linarith only [mul_le_mul_of_nonneg_left (youngF ha hb hg (hu' i) (hv' j) (hd' i)) (hw i j)]

/-- Special Schatten-5 block inequality. Requires the left block and the left
    cross product to be diagonal in the same basis. The right block is
    arbitrary positive semidefinite; all bounds allow vanishing norms. -/
theorem restrict [DecidableEq m] (u d : n → ℝ) (Q : Matrix m m ℂ) (B : Matrix n m ℂ)
    (hB : B * Bᴴ = rd (fun i => (d i)^2)) (hQ : Q.PosSemidef)
    (hu : ∀ i, 0 ≤ u i) (hd : ∀ i, 0 ≤ d i)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hua : (∑ i, u i ^ 5) ≤ a ^ 5) (hdb : (∑ i, d i ^ 5) ≤ b ^ 5)
    (hqc : (Q^5).trace.re ≤ c ^ 5) :
    ((fromBlocks (rd u) B Bᴴ Q)^5).trace.re ≤ 
      a^5+c^5+5*b^2*(a+c)*(a^2+c^2+b^2) := by
  obtain ⟨v, X, hv, he, hX, hr⟩ := reduced u d Q B hB hQ
  obtain ⟨w, hw, hrow, hcol, hwX⟩ := coupling X d hX
  rw [he] at hqc
  rw [hr]
  simp only [hwX]
  exact add_le_add (add_le_add hua hqc)
    (sum_Young u d v w hw hrow hcol hu hd hv a b c ha hb hc hua hdb hqc)

end G12.Block
#print axioms G12.Block.restrict
