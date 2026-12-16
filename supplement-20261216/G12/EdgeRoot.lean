import G12.EdgeDual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace G12.EdgeDual
open G12.GraphReduction G12.Finite Finset Real
open scoped Classical
variable {G : Type} [Fintype G] [AddCommGroup G]

def rootWeights (e : E) (w v : G → ℝ) (j : E) (x : G) := if j=e then v x else w x

def other (e : E) (w : G → ℝ) (p : Grid G) :=
  ∏ j ∈ univ.erase e, w (lab p j)

/-- Normalized completion at one fixed sum. The support variables are never divided by zero. -/
def rooted (e : E) (w : G → ℝ) (z : G) :=
  (Fintype.card G : ℝ)^5 / (∑ x,w x)^14 * ∑ p : Grid G, if lab p e=z then other e w p else 0

def rt (e : E) (w : G → ℝ) (z : G) := (rooted e w z) ^ ((14:ℝ)⁻¹)

lemma scale (e : E) (w v : G → ℝ) (hw : 0 < ∑ x,w x) :
    score (rootWeights e w v) = (∑ x,w x)^14 * ∑ z, v z * rooted e w z := by
  have he (p : Grid G) : (∏ j, rootWeights e w v j (lab p j)) =
      v (lab p e) * other e w p := by
    rw [← mul_prod_erase _ _ (mem_univ e)]
    congr 1
    · simp [rootWeights]
    · apply prod_congr rfl; intro j hj
      simp [rootWeights,(mem_erase.mp hj).1]
  unfold score rooted
  simp only [he]
  have hsum : (∑ z, v z * ((Fintype.card G : ℝ)^5 / (∑ x,w x)^14 *
        ∑ p : Grid G, if lab p e=z then other e w p else 0)) =
      (Fintype.card G : ℝ)^5 / (∑ x,w x)^14 * ∑ p : Grid G, v (lab p e) * other e w p := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp
    ring
  rw [hsum,← mul_assoc, mul_div_cancel₀ _ (by positivity)]

lemma positive (e : E) {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) (z : G) (hz : 0 < w z) :
    0 < rooted e w z := by
  have ht : 0 < ∑ x,w x := sum_pos' (fun i _ => hw i) ⟨z,mem_univ _,hz⟩
  unfold rooted
  apply mul_pos (by positivity)
  apply sum_pos'
  · intro p _
    split
    · exact prod_nonneg fun _ _ => hw _
    · exact le_rfl
  · let p : Grid G := (fun _ => z, fun _ => 0)
    have h (j : E) : lab p j = z := by simp [lab,p]
    refine ⟨p,mem_univ _,?_⟩
    rw [if_pos (h e)]
    apply prod_pos
    exact fun j _ => by rw [h]; exact hz

lemma rt_id (e : E) {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) (z : G) (hz : 0 < w z) :
    0 < rt e w z ∧ (rt e w z)^14 = rooted e w z := by
  have h := positive e hw z hz
  exact ⟨Real.rpow_pos_of_pos h _, by
    simpa [rt] using Real.rpow_inv_natCast_pow h.le (by decide : 14≠0)⟩

def Harmonic (e : E) : Prop := ∀ (D : Type) [AddCommGroup D] [Fintype D]
    (w : D → ℝ), (∀ x, 0 ≤ w x) → (∑ z, w z / rt e w z) ≤ ∑ x,w x

def Smooth (e : E) : Prop := ∀ (D : Type) [AddCommGroup D] [Fintype D]
    (w : D → ℝ), (∀ x, 0 ≤ w x) → 0 ≤ ∑ z, w z * log (rooted e w z)

theorem harmonic_of_all (h : AllWeights) (e : E) : Harmonic e := by
  intro D _ _ w hw
  by_cases h0 : ∃ x, 0 < w x
  · obtain ⟨x,hx⟩ := h0
    have htot : 0 < ∑ z,w z := sum_pos' (fun z _ => hw z) ⟨x,mem_univ _,hx⟩
    let v : D → ℝ := fun z => w z / (rt e w z)^15
    let b : D → ℝ := fun z => w z / rt e w z
    have hv (z : D) : 0 ≤ v z := by
      rcases (hw z).eq_or_lt with hz|hz
      · simp [v,← hz]
      exact div_nonneg hz.le (pow_nonneg (rt_id e hw z hz).1.le _)
    have hb (z : D) : 0 ≤ b z := by
      rcases (hw z).eq_or_lt with hz|hz
      · simp [b,← hz]
      exact div_nonneg hz.le (rt_id e hw z hz).1.le
    have hp (z : D) : b z ^ 15 = ∏ j, rootWeights e w v j z := by
      rw [← mul_prod_erase _ _ (mem_univ e)]
      have hu : (∏ j ∈ univ.erase e, rootWeights e w v j z) = w z ^ 14 := by
        calc
          _ = ∏ _j ∈ univ.erase e, w z := by
            apply prod_congr rfl; intro j hj
            simp [rootWeights,(mem_erase.mp hj).1]
          _ = _ := by rw [prod_const,card_erase_of_mem (mem_univ e),card_univ]; rfl
      rw [hu, show rootWeights e w v e z = v z by simp [rootWeights]]
      unfold v b
      rw [div_pow]
      simp only [div_eq_mul_inv]
      ring
    have eq (z : D) : v z * rooted e w z = b z := by
      rcases (hw z).eq_or_lt with hz|hz
      · simp [v,b,← hz]
      obtain ⟨hr,hr'⟩ := rt_id e hw z hz
      unfold v b; rw [← hr']
      field_simp
    have h15 := h D (rootWeights e w v) b (by
      intro j z; unfold rootWeights; split <;> [exact hv _;exact hw _]) hb hp
    rw [scale _ _ _ htot, sum_congr rfl (fun i _ => eq i)] at h15
    by_contra! bad
    change (∑ z,w z) < ∑ z,b z at bad
    have strict := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ bad htot.le (by decide : 14≠0)) (htot.trans bad)
    rw [← pow_succ] at strict
    exact h15.not_gt strict
  · push Not at h0
    have hz : ∀ x, w x=0 := fun x => le_antisymm (h0 x) (hw x)
    simp [hz]

theorem smooth_of_harmonic {e : E} (h : Harmonic e) : Smooth e := by
  intro D _ _ w hw
  have step (z : D) :
      14*(w z - w z / rt e w z) ≤ w z * log (rooted e w z) := by
    rcases (hw z).eq_or_lt with hz|hz
    · simp [← hz]
    obtain ⟨hr,hr'⟩ := rt_id e hw z hz
    have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hr)) hz.le
    rw [log_inv] at t
    rw [← hr',log_pow,div_eq_mul_inv]
    norm_num
    linarith only [t]
  have t := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [← mul_sum,sum_sub_distrib] at t
  exact (mul_nonneg (by norm_num) (sub_nonneg.mpr (h D w hw))).trans t

theorem diagonal_of_smooth {e : E} (h : Smooth e) (w : G → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x,w x)^15 ≤ score (fun _ => w) := by
  have ha : 0 ≤ ∑ z,w z := sum_nonneg fun z _ => hw z
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha,zero_pow (by decide : 15≠0)]
    exact score_nonneg fun _ => hw
  have step (z : G) : w z * log (rooted e w z) ≤ w z * rooted e w z - w z := by
    rcases (hw z).eq_or_lt with hz|hz
    · simp [← hz]
    rw [← mul_sub_one]
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (positive e hw z hz)) hz.le
  have t := (h G w hw).trans (sum_le_sum (s:=univ) (fun i _ => step i))
  rw [sum_sub_distrib] at t
  rw [show (fun _ : E => w) = rootWeights e w w by funext j z; simp [rootWeights],
    scale _ _ _ ha, show (∑ x,w x)^15 = (∑ x,w x)^14 * ∑ x,w x by ring]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp t) (pow_nonneg ha.le _)

theorem green_of_smooth {e : E} (h : Smooth e) : GreenAll := by
  intro D _ _ A
  have hb : ∀ z, 0 ≤ bits A z := by intro z; unfold bits; split <;> norm_num
  have hc := diagonal_of_smooth h _ hb
  rw [show (fun _ : E => bits A) = mix (bits A) (bits A) by funext j z; simp [mix],
      bit_total,bit_score] at hc
  exact_mod_cast hc

theorem iff_harmonic (e : E) : GreenAll ↔ Harmonic e :=
  ⟨fun h => harmonic_of_all (forward h) e, fun h => green_of_smooth (smooth_of_harmonic h)⟩

theorem iff_smooth (e : E) : GreenAll ↔ Smooth e :=
  ⟨fun h => smooth_of_harmonic (harmonic_of_all (forward h) e), green_of_smooth⟩

#print axioms iff_harmonic
#print axioms iff_smooth
end G12.EdgeDual

