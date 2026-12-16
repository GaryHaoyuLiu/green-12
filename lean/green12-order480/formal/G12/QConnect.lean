import G12.QBase

noncomputable section
namespace G12.Finite
open Finset Matrix G12.Projection G12.TraceMix
open scoped BigOperators ComplexConjugate ComplexOrder
variable {G : Type} [AddCommGroup G] [Fintype G] [LinearOrder (Dual G)]
open G12.Deficit



def canonical (ι : Type) [LinearOrder ι] : DecidableEq (E ι) := inferInstance

section
variable {ι : Type} [Fintype ι] [LinearOrder ι] [AddCommGroup ι]
lemma small_dec (de : DecidableEq (E ι)) (u : ι → ℝ) (F α : ι → ℂ)
    (hm : ∀ i, ‖F i‖ = u i)
    (hz : F 0 = 0) (hF : ∀ i, F (-i) = conj (F i)) (hα : ∀ i, ‖α i‖ = 1)
    (hx : X u ≤ 21/200) :
    letI := de
    ((6:ℝ) • diagR (d u) + R u F α).PosSemidef →
    ((6:ℝ) • diagR (d u) - R u F α).PosSemidef →
    tr ((diagR (d u) + R u F α)^5) ≤ 77/20 * tr (diagR (d u)^5) +
    233 * (X u^3 - X u * deficit u) := by
  rw [Subsingleton.elim de (canonical ι)]
  exact Projection.small u F α hm hz hF hα hx

omit [AddCommGroup ι] in
lemma diag_dec (de : DecidableEq (E ι)) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    letI := de
    27 * tr (diagR (d u)^5)^2 ≤ X u^5 := by
  rw [Subsingleton.elim de (canonical ι)]
  exact (Projection.diag_bound u hu).2
end

open scoped Classical
theorem projection_bound (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (hc : ∀ z, f z ≤ 7) (hx : X (u f) ≤ 21/200) :
    ((blockQ f)^5).trace.re ≤ 77/20 * tr (diagR (d (u f))^5) +
      233*(X (u f)^3 - X (u f)*deficit (u f)) := by
  obtain ⟨hl,hu⟩ := sandwich f hn hf 6 (by norm_num) (by norm_num; exact hc)
  rw [blockQ_expansion f hn hf]
  exact small_dec inferInstance (u f) (redft f) (phase f) (red_norm f)
    (by simp [redft]) (red_neg f) (phase_norm f) hx hl hu

set_option maxHeartbeats 200000 in
theorem small_given_AB (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (hc : ∀ z, f z ≤ 7) (hx : X (u f) ≤ 21/200)
    (ha : 6^6*(∑ i, firstDiag f i^5) ≤ 5^5*X (u f))
    (hb : 4*27^9*(∑ i, crossDiag f i^5)^4 ≤ 4^9*6^3*X (u f)^9*deficit (u f)) :
    1 ≤ ((transfer f)^5).trace.re := by
  have hr := projection_bound f hn hf hc hx
  have hk := diag_dec inferInstance (u f) (un f)
  have h0 := X_nonneg (u f)
  obtain ⟨he0, he⟩ := deficit_range (u f)
  have hde : 0 ≤ X (u f)^3-X (u f)*deficit (u f) := by
    nlinarith only [mul_le_mul_of_nonneg_left he h0]
  have hsmall := Small.small (firstDiag f) (crossDiag f) (blockQ f) (blockB f)
    (blockB_diag f hn hf) (Matrix.posSemidef_conjTranspose_mul_self _)
    (firstDiag_nn f hn hf) (fun _ => Real.sqrt_nonneg _) (X (u f)) (deficit (u f))
    _ h0 hx he0 he ha hb hk (hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) hde)))
  have ht := block_bound f hn hf
  rw [fourth_plus_one f hf, blockA_diag f hn hf] at ht
  linarith only [ht,hsmall,pow_nonneg h0 3,pow_nonneg h0 4,pow_nonneg h0 5]

#print axioms small_given_AB
end G12.Finite
