import G12.Block
import Seventh
open Matrix Unitary
open scoped ComplexOrder ComplexConjugate Matrix

namespace G12.Small

lemma normalized {x e : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 21/200)
    (he : 0 ≤ e) (he' : e ≤ x^2) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ x = 21/200*u^10 ∧ e = x^2*v^10 := by
  let u := (x/(21/200)) ^ ((10:ℝ)⁻¹)
  let v := (e/x^2) ^ ((10:ℝ)⁻¹)
  have u0 : 0 ≤ x/(21/200) := by positivity
  have v0 : 0 ≤ e/x^2 := by positivity
  have uv : e/x^2 ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    exact (div_le_one (sq_pos_of_ne_zero h)).mpr he'
  refine ⟨u, v, Real.rpow_nonneg u0 _, Real.rpow_le_one u0 ((div_le_one (by norm_num)).mpr hx') (by positivity),
    Real.rpow_nonneg v0 _, Real.rpow_le_one v0 uv (by positivity), ?_, ?_⟩
  · have hu : u^10 = x/(21/200) := by
      simpa using Real.rpow_inv_natCast_pow u0 (by decide : (10:ℕ) ≠ 0)
    rw [hu]; ring
  · have hv : v^10 = e/x^2 := by
      simpa using Real.rpow_inv_natCast_pow v0 (by decide : (10:ℕ) ≠ 0)
    rw [hv]
    by_cases h : x = 0
    · simp [h] at he' ⊢
      exact le_antisymm he' he
    field_simp

lemma c_bound {u v x e k r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hxu : x = 21/200*u^10) (hev : e = x^2*v^10)
    (hk : 27*k^2 ≤ x^5) (hr : r ≤ 77/20*k + 466*(x^3-x*e)) :
    r ≤ x*((5164-5138*v^10)*u^7/1000) := by
  have hup (i j : ℕ) (h : i ≤ j) : u^j ≤ u^i := pow_le_pow_of_le_one hu hu' h
  have hk1 : 77/20*k ≤ x*26*u^7/1000 := by
    rw [hxu] at hk ⊢
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    linarith only [hk, hup 34 50 (by decide), pow_nonneg hu 34]
  have hk2 : 466*(x^3-x*e) ≤ x*5138*(1-v^10)*u^7/1000 := by
    rw [hev, hxu]
    have h : 0 ≤ 1-v^10 := sub_nonneg.mpr (pow_le_one₀ hv hv')
    linarith only [mul_le_mul_of_nonneg_right (hup 17 30 (by decide)) h, 
      mul_nonneg (pow_nonneg hu 17) h]
  linarith only [hr, hk1, hk2]

lemma b_bound {u v x e b z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hxu : x = 21/200*u^10) (hev : e = x^2*v^10) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hz' : z^5 = x) (hb' : b^2 = 56/1000*u^7*v) (D : ℝ)
    (hD : 4*27^9*D^4 ≤ 4^9*6^3*x^9*e) :
    D ≤ (z*b)^5 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  have eq : ((z*b)^5)^4 = x^4*(b^2)^10 := by rw [← hz']; ring
  rw [eq, hb', hxu]
  rw [hev, hxu] at hD
  linarith only [hD, mul_nonneg (pow_nonneg hu 110) (pow_nonneg hv 10)]

lemma fifth_root {x : ℝ} (hx : 0 ≤ x) : ∃ z : ℝ, 0 ≤ z ∧ z^5 = x :=
  ⟨x^((5 : ℝ)⁻¹), Real.rpow_nonneg hx _, by
    simpa using Real.rpow_inv_natCast_pow hx (by decide : (5:ℕ) ≠ 0)⟩

noncomputable def cost (a b c : ℝ) := a^5+c^5+5*b^2*(a+c)*(a^2+c^2+b^2)

set_option maxHeartbeats 900000 in
theorem bounds (A D R x e k : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 21/200)
    (he : 0 ≤ e) (he' : e ≤ x^2) (ha : 6^6*A ≤ 5^5*x)
    (hb : 4*27^9*D^4 ≤ 4^9*6^3*x^9*e)
    (hk : 27*k^2 ≤ x^5) (hr : R ≤ 77/20*k + 466*(x^3-x*e)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ A ≤ a^5 ∧ D ≤ b^5 ∧ R ≤ c^5 ∧
        cost a b c ≤ 5*x+10*x^2 ∧ (0 < x → cost a b c < 5*x+10*x^2) := by
  obtain ⟨u, v, hu, hu', hv, hv', hxu, hev⟩ := normalized hx hx' he he'
  obtain ⟨z, hz, hz'⟩ := fifth_root hx
  have hv10 : v^10 ≤ 1 := pow_le_one₀ hv hv'
  have hpp : 0 ≤ 5164-5138*v^10 := by linarith
  obtain ⟨c, hc, hc'⟩ := fifth_root (show 0 ≤ (5164-5138*v^10)*u^7/1000 by positivity)
  let b := Real.sqrt (56/1000*u^7*v)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb' : b^2 = 56/1000*u^7*v := Real.sq_sqrt (by positivity)
  have hc100 : 100*c ≤ 139 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num)
    linarith only [hc', pow_le_one₀ hu hu' (n:=7), mul_nonneg (pow_nonneg hv 10) (pow_nonneg hu 7)]
  have hsmall := Seventh.small (59/100) (b^2) c u v (by norm_num) (sq_nonneg b) hc
    hu hu' hv hv' (by norm_num) (by linarith) hc100 (by linarith)
  have hcost : cost (59/100) b c < 5 + 10*x := by
    unfold cost
    linarith only [hsmall, hxu]
  have hid : cost (z*(59/100)) (z*b) (z*c) = x * cost (59/100) b c := by
    unfold cost
    rw [← hz']
    ring
  refine ⟨z*(59/100), z*b, z*c, by positivity, by positivity, by positivity, ?_, 
    b_bound hu hv hxu hev hb0 hz hz' hb' D hb, ?_, ?_, ?_⟩
  · rw [mul_pow, hz']
    linarith only [ha, hx]
  · rw [mul_pow, hz', hc']
    exact c_bound hu hu' hv hv' hxu hev hk hr
  · rw [hid]
    linarith only [mul_le_mul_of_nonneg_left hcost.le hx]
  · intro h
    rw [hid]
    linarith only [mul_lt_mul_of_pos_left hcost h]

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem small (u d : n → ℝ) (Q : Matrix m m ℂ) (B : Matrix n m ℂ)
    (hB : B * Bᴴ = Block.rd (fun i => (d i)^2)) (hQ : Q.PosSemidef)
    (hu : ∀ i, 0 ≤ u i) (hd : ∀ i, 0 ≤ d i)
    (x e k : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 21/200)
    (he : 0 ≤ e) (he' : e ≤ x^2) (ha : 6^6*(∑ i, u i^5) ≤ 5^5*x)
    (hb : 4*27^9*(∑ i, d i^5)^4 ≤ 4^9*6^3*x^9*e)
    (hk : 27*k^2 ≤ x^5) (hr : (Q^5).trace.re ≤ 77/20*k + 466*(x^3-x*e)) :
    ((fromBlocks (Block.rd u) B Bᴴ Q)^5).trace.re ≤ 5*x+10*x^2 := by
  obtain ⟨a,b,c,h1,h2,h3,h4,h5,h6,h7,_⟩ := bounds _ _ _ _ _ _ hx hx' he he' ha hb hk hr
  exact (Block.restrict u d Q B hB hQ hu hd a b c h1 h2 h3 h4 h5 h6).trans h7

end G12.Small
#print axioms G12.Small.small
