import G12.Swap
import G12.Rungs

/- Fintype version of the ten-coordinate problem with repeated variables. -/
noncomputable section
namespace G12.Finite
open Finset Matrix
open scoped BigOperators ComplexConjugate Classical ComplexOrder
variable {G : Type} [AddCommGroup G] [Fintype G]

def dens (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (Fintype.card G : ℝ) / A.card else 0

def rel (A : Finset G) (a b : G) := decide (a+b ∈ A)

def labelledCount (A : Finset G) : ℕ :=
  (univ.filter fun t : Green.Tuple G => Green.valid (rel A) t).card

lemma densNN (A : Finset G) (x : G) : 0 ≤ dens A x := by
  unfold dens
  split <;> positivity

lemma densMean (A : Finset G) (ha : A.Nonempty) : (𝔼 z, (dens A z : ℂ)) = 1 := by
  have hm : (A.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ha
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp [dens, apply_ite, hm, hN, mul_div_cancel₀]

def link (f : G → ℝ) (p q : G × G) : ℂ :=
  (weights f p : ℂ)^2 * (f (p.1+q.2) : ℂ) * (f (q.1+p.2) : ℂ)

lemma link_walk (f : G → ℝ) (a b c d e : G × G) :
    transfer f a b * (transfer f b c * (transfer f c d * (transfer f d e * transfer f e a))) =
    link f a b * (link f b c * (link f c d * (link f d e * link f e a))) := by
  simp only [transfer, Matrix.of_apply, link, pow_two]
  ac_rfl

lemma link_dens (A : Finset G) (p q : G × G) :
    link (dens A) p q = ((Fintype.card G : ℂ) / (A.card : ℂ)^3) *
      (G12.Rungs.ind (Green.rung (rel A) p && Green.edge (rel A) p q) : ℂ) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [link, weights, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt (densNN A _)]
  simp only [
    G12.Rungs.ind, Green.rung, Green.edge, rel, Bool.and_eq_true, decide_eq_true_eq, dens]
  by_cases h : p.1+p.2 ∈ A
  · by_cases h₁ : p.1+q.2 ∈ A
    · by_cases h₂ : q.1+p.2 ∈ A
      · have hm : (A.card : ℂ) ≠ 0 :=
          by exact_mod_cast Finset.card_ne_zero.mpr (show A.Nonempty from ⟨_, h⟩)
        simp only [h,h₁,h₂, if_true, and_self, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
          Nat.cast_one]
        field_simp
      · simp [h,h₁,h₂]
    · simp [h,h₁]
  · simp [h]

lemma walk_valid (A : Finset G) (a b c d e : G × G) :
    link (dens A) a b * (link (dens A) b c * (link (dens A) c d * (link (dens A) d e * link (dens A) e a))) =
      ((Fintype.card G : ℂ) / (A.card : ℂ)^3)^5 *
      (G12.Rungs.ind (Green.valid (rel A) (Green.unpair (a,b,c,d,e))) : ℂ) := by
  simp only [link_dens, Green.rung, Green.edge, Green.valid, Green.unpair,
    G12.Rungs.ind_and, Nat.cast_mul, pow_succ, pow_zero, one_mul]
  ac_rfl

lemma trace5 {X : Type} [Fintype X] [DecidableEq X] (T : Matrix X X ℂ) :
    (T^5).trace = ∑ z : Green.Five X,
      T z.1 z.2.1 * (T z.2.1 z.2.2.1 * (T z.2.2.1 z.2.2.2.1 *
        (T z.2.2.2.1 z.2.2.2.2 * T z.2.2.2.2 z.1))) := by
  simp only [Matrix.trace, Matrix.diag_apply, pow_succ', pow_zero, mul_one,
    Matrix.mul_apply, Fintype.sum_prod_type, mul_sum]

theorem trace_count (A : Finset G) :
    ((transfer (dens A))^5).trace =
      ((Fintype.card G : ℂ) / (A.card : ℂ)^3)^5 * labelledCount A := by
  have h (t : Green.Tuple G) :
      ((G12.Rungs.ind (Green.valid (rel A) t)) : ℂ) = if Green.valid (rel A) t then 1 else 0 := by
    simp [G12.Rungs.ind, apply_ite]
  rw [trace5]
  simp only [link_walk, walk_valid, ← mul_sum]
  congr 1
  let e : Green.Walk G ≃ Green.Tuple G :=
    ⟨Green.unpair, Green.pair, Green.pair_unpair, Green.unpair_pair⟩
  rw [Fintype.sum_equiv e _ (fun z => (G12.Rungs.ind (Green.valid (rel A) z) : ℂ)) (by intro a; rfl)]
  simp [h, labelledCount]

/-- The only analytic goal for any fixed nonempty A is a unit fifth trace. -/
theorem count_iff (A : Finset G) (ha : A.Nonempty) :
    A.card^15 ≤ (Fintype.card G)^5 * labelledCount A ↔
      1 ≤ ((transfer (dens A))^5).trace.re := by
  rw [trace_count, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast A.card,
      ← Complex.ofReal_natCast (labelledCount A), ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, div_pow, ← pow_mul,
      div_mul_eq_mul_div, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ha)) _), one_mul]
  norm_cast

/-- Finite spectral certificate: the negative Gram only needs to fit
the Fourier fourth-power surplus. -/
theorem count_via_gram (A : Finset G) (ha : A.Nonempty)
    (budget : (((negBlock (dens A))ᴴ * negBlock (dens A))^5).trace.re ≤
      (∑ i : Dual G, ‖ft (dens A) i‖^4)^5 - 1) :
    A.card^15 ≤ (Fintype.card G)^5 * labelledCount A := by
  rw [count_iff A ha]
  linarith [transfer_bound (dens A) (densNN A) (densMean A ha)]

#print axioms trace_count
#print axioms count_iff
#print axioms count_via_gram

end G12.Finite
