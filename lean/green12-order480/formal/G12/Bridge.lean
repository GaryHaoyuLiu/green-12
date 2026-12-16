import G12.BigTrace
import G12.Ordered
import G12.Deficit

noncomputable section
namespace G12.Finite
open Matrix Finset
open scoped BigOperators ComplexConjugate Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma ft_zero_unit (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) : ‖ft f 0‖ = 1 := by
  simp [ft,hf]

lemma power_split (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) (k : ℕ) (hk : k ≠ 0) :
    (∑ i, ‖ft f i‖^k) = 1 + ∑ i, (u f i)^k := by
  rw [← show (∑ i : Dual G, if i=0 then (1:ℝ) else 0) = 1 by simp, ←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i=0
  · subst i
    simp [u,ft_zero_unit f hf,hk]
  · simp [u,hi]

theorem energy_eq (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) :
    (∑ i, ‖ft f i‖^4) = 1 + Deficit.X (u f) := power_split f hf 4 (by decide)

theorem ft_parseval (f : G → ℝ) : (∑ i, ‖ft f i‖^2) = (𝔼 z, f z^2) := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum,Complex.ofReal_expect]
  calc
    _ = ∑ i : Dual G, ft f i * ft f (-i) := by
      simp only [ftNeg,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    _ = ∑ i : Dual G, 𝔼 z, ft f i * ((f z : ℂ)*i z) := by
      refine sum_congr rfl fun i _ => ?_
      rw [←mul_expect]
      simp [ft, AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
    _ = _ := by
      rw [← expect_sum_comm]
      refine congrArg (fun h : G → ℂ => 𝔼 z, h z) (funext fun z => ?_)
      change (∑ i : Dual G, ft f i * ((f z : ℂ)*i z)) = ((f z^2 : ℝ) : ℂ)
      simp_rw [mul_left_comm (ft f _) (f z : ℂ)]
      rw [←mul_sum, invFourier, Complex.ofReal_pow,sq]

omit [AddCommGroup G] in
theorem mean_real (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) : (𝔼 z, f z) = 1 := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_expect,hf,Complex.ofReal_one]

theorem u_sq_bound (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (hub : ∀ z, f z ≤ 7) : (∑ i, (u f i)^2) ≤ 6 := by
  have h : (𝔼 z, f z^2) ≤ 7*(𝔼 z, f z) := by
    rw [mul_expect]
    exact expect_le_expect fun z _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hub z) (hn z)
  rw [←ft_parseval, power_split f hf 2 (by decide),mean_real f hf] at h
  linarith

def host (f : G → ℝ) (a b : G) : ℝ := f (a+b)

theorem host_row (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) (a : G) :
    ∑ b, host f a b = (Fintype.card G : ℝ) := by
  have h := mean_real f hf
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff (by positivity),one_mul] at h
  exact (Fintype.sum_equiv (Equiv.addLeft a) _ f (fun _ => rfl)).trans h

theorem host_col (f : G → ℝ) (hf : (𝔼 z, (f z : ℂ)) = 1) (b : G) :
    ∑ a, host f a b = (Fintype.card G : ℝ) := by
  simpa only [host, add_comm b] using host_row f hf b

theorem host_root (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (p : G × G) :
    Rect.root (host f) p = weights f p := by
  simp only [Rect.root,Rect.mass,host,weights,Real.sqrt_div (hn _),
    Real.sqrt_sq (by positivity : (0:ℝ) ≤ Fintype.card G)]

theorem host_transfer (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) :
    (Rect.op (host f)).map Complex.ofRealHom = transfer f := by
  ext p q : 1
  change (↑(Rect.root (host f) p * Rect.root (host f) q *
    (f (p.1+q.2) * f (q.1+p.2))) : ℂ) = _
  simp only [host_root f hn,Complex.ofReal_mul,transfer,of_apply,mul_assoc]

theorem host_trace (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) :
    ((transfer f)^5).trace.re = (Rect.op (host f)^5).trace := by
  rw [←host_transfer f hn,←Matrix.map_pow]
  simp [Matrix.trace,Complex.re_sum]

theorem host_energy (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) :
    Rect.mom (host f) 1 = ∑ i, ‖ft f i‖^4 := by
  have hnn : ∀ a b, 0 ≤ host f a b := fun _ _ => hn _
  rw [← (Rect.moments _ hnn).1,← Rect.root_op _ hnn,dotProduct_comm]
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_pow,←rayleigh f hn,←host_transfer f hn]
  have ha : wvec f = fun p => (Rect.root (host f) p : ℂ) := by
    ext p : 1
    simp [wvec,host_root f hn]
  rw [ha]
  simp [dotProduct,mulVec,Complex.ofReal_sum,Complex.ofReal_mul]

theorem transfer_large (f : G → ℝ) (hn : ∀ z, 0 ≤ f z) (hf : (𝔼 z, (f z : ℂ)) = 1)
    (hub : ∀ z, f z ≤ 7) (hx : 21/200 ≤ Deficit.X (u f)) :
    1 < ((transfer f)^5).trace.re := by
  rw [host_trace f hn]
  apply Rect.tr_large (host f) (fun _ _ => hn _) (fun _ _ => hub _) (host_row f hf) (host_col f hf)
  rw [host_energy f hn, energy_eq f hf]
  linarith
end G12.Finite
#print axioms G12.Finite.transfer_large
#print axioms G12.Finite.u_sq_bound
