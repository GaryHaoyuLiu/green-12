import G12.TypeOrbit
import G12.GraphLabels
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
namespace G12.EdgeDual
open G12.GraphReduction G12.Finite Finset Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
variable {G : Type} [Fintype G] [AddCommGroup G]

/-- Green's statement with the original ordered count. -/
def GreenAll : Prop := ∀ (D : Type) [AddCommGroup D] [Fintype D] (A : Finset D),
    A.card^15 ≤ Fintype.card D^5 * labelledCount A

/-- Unnormalized score; the desired RHS is (∑ b)^15. -/
def score (w : E → G → ℝ) : ℝ :=
  (Fintype.card G : ℝ)^5 * ∑ p : Grid G, ∏ e, w e (lab p e)

def AllWeights : Prop := ∀ (D : Type) [AddCommGroup D] [Fintype D]
    (w : E → D → ℝ) (b : D → ℝ), (∀ e x, 0 ≤ w e x) → (∀ x, 0 ≤ b x) →
    (∀ x, b x^15 = ∏ e, w e x) → (∑ x, b x)^15 ≤ score w

def word (k : ℕ) (b : G → ℝ) (s : Fin k → G) := ∏ i, b (s i)

lemma word_nonneg (k : ℕ) {b : G → ℝ} (hb : ∀ x, 0 ≤ b x) (s : Fin k → G) :
    0 ≤ word k b s := prod_nonneg fun _ _ => hb _

lemma word_total (k : ℕ) (b : G → ℝ) :
    (∑ s, word k b s) = (∑ x, b x)^k := by
  unfold word
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin k) (x : G) => b x)).symm

def unzip (k : ℕ) : (Fin k → Grid G) ≃ Grid (Fin k → G) where
  toFun q := (fun i j => (q j).1 i,fun i j => (q j).2 i)
  invFun p := fun j => (fun i => p.1 i j,fun i => p.2 i j)
  left_inv _ := rfl
  right_inv _ := rfl

lemma tensor_score (k : ℕ) (w : E → G → ℝ) :
    score (fun e => word k (w e)) = (score w)^k := by
  unfold score
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_pow,pow_right_comm]
  congr 1
  rw [← Equiv.sum_comp (unzip (G:=G) k)]
  have h := word_total k (G:=Grid G) (fun p => ∏ e, w e (lab p e))
  rw [← h]
  apply sum_congr rfl
  intro q _
  unfold word
  exact Finset.prod_comm (f:=fun e i => w e (lab (q i) e))

lemma score_nonneg {w : E → G → ℝ} (hw : ∀ e x, 0 ≤ w e x) : 0 ≤ score w :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _)

lemma indicator_bound {D : Type} [AddCommGroup D] [Fintype D] (A : Finset D)
    (hg : A.card^15 ≤ Fintype.card D^5 * labelledCount A)
    (w : E → D → ℝ) (h : ∀ e x, 0 ≤ w e x) (v : ℝ) (hv : 0 ≤ v)
    (c : ∀ p, valid A p → v = ∏ e, w e (lab p e)) :
    (A.card : ℝ)^15 * v ≤ score w := by
  have h' : (A.card : ℝ)^15 ≤ (Fintype.card D : ℝ)^5 * labelledCount A := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_right h' hv).trans ?_
  rw [mul_assoc, count, Nat.cast_sum, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum; intro p _
  by_cases hc : valid A p
  · simp only [if_pos hc,Nat.cast_one,one_mul, c p hc,le_refl]
  · simp only [if_neg hc,Nat.cast_zero,zero_mul]
    exact prod_nonneg fun _ _ => h _ _

/-- Any single type orbit, no positivity or nonemptiness beyond nonnegative weights. -/
theorem one_layer {k : ℕ} {w : E → G → ℝ} {b : G → ℝ} (hw : ∀ e x, 0 ≤ w e x)
    (hb : ∀ x, 0 ≤ b x) (hprod : ∀ x, b x^15 = ∏ e, w e x)
    (B : Finset (Fin k → G))
    (horb : ∀ s ∈ B, ∀ t ∈ B, ∃ σ : Equiv.Perm (Fin k), s ∘ σ = t)
    (hg : B.card^15 ≤ Fintype.card (Fin k → G)^5 * labelledCount B) :
    (∑ s ∈ B, word k b s)^15 ≤ (score w)^k := by
  rcases B.eq_empty_or_nonempty with h|⟨s,hs⟩
  · simp only [h,sum_empty,zero_pow (by decide : 15≠0)]
    exact pow_nonneg (score_nonneg hw) _
  have he (f : G → ℝ) (t : Fin k → G) (ht : t ∈ B) : word k f t = word k f s := by
    obtain ⟨σ,rfl⟩ := horb s hs t ht
    exact Equiv.prod_comp σ (fun i => f (s i))
  rw [sum_congr (s₂:=B) (g:=fun _ => word k b s) rfl (he b),
      sum_const,nsmul_eq_mul,mul_pow,← tensor_score]
  refine indicator_bound B hg _ (fun e => word_nonneg k (hw e)) _
      (pow_nonneg (word_nonneg k hb s) _) ?_
  intro p hp
  calc
    _ = ∏ e, word k (w e) s := by
      unfold word
      rw [← prod_pow, prod_comm (s:=univ) (t:=univ) (f:=fun e i => w e (s i))]
      exact prod_congr rfl fun i _ => hprod _
    _ = _ := prod_congr rfl fun e _ => (he (w e) _ (hp e)).symm

#print axioms one_layer

def layer (k : ℕ) (d : G → Fin (k+1)) :=
  univ.filter fun s : Fin k → G => TypeOrbit.hist s = d

lemma lump (k : ℕ) (b : G → ℝ) :
    ∃ d : G → Fin (k+1), (∑ x, b x)^k ≤ ((k:ℝ)+1)^(Fintype.card G) *
      ∑ s ∈ layer k d, word k b s := by
  let m := fun d : G → Fin (k+1) => ∑ s ∈ layer k d, word k b s
  obtain ⟨d,_,hd⟩ := exists_max_image univ m univ_nonempty
  refine ⟨d, ?_⟩
  calc
    _ = ∑ e, m e := by
      rw [← word_total]
      exact (sum_fiberwise_of_maps_to (g:=TypeOrbit.hist)
        (fun i _ => mem_univ _) (word k b)).symm
    _ ≤ ∑ _e : G → Fin (k+1), m d := sum_le_sum hd
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin]
      simp only [m,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

theorem finite_loss {w : E → G → ℝ} {b : G → ℝ} (hw : ∀ e x, 0 ≤ w e x)
    (hb : ∀ x, 0 ≤ b x) (hprod : ∀ x, b x^15 = ∏ e, w e x)
    (k : ℕ) (hg : ∀ d : G → Fin (k+1), (layer k d).card^15 ≤
      Fintype.card (Fin k → G)^5 * labelledCount (layer k d)) :
    ((∑ x, b x)^15)^k ≤ ((k:ℝ)+1)^(Fintype.card G*15) * (score w)^k := by
  obtain ⟨d,hd⟩ := lump k b
  have horb : ∀ s ∈ layer k d, ∀ t ∈ layer k d, ∃ σ : Equiv.Perm (Fin k), s ∘ σ = t := by
    intro s hs t ht
    exact TypeOrbit.same_type s t ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)
  have he := one_layer hw hb hprod (layer k d) horb (hg d)
  have h := pow_le_pow_left₀ (pow_nonneg (sum_nonneg (fun x _ => hb x)) k) hd 15
  rw [pow_right_comm, mul_pow] at h
  rw [pow_mul _ (Fintype.card G) 15]
  exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))

lemma remove_loss (d : ℕ) {x y : ℝ} (hy : 0 ≤ y)
    (h : ∀ k : ℕ, x^k ≤ ((k:ℝ)+1)^d*y^k) : x ≤ y := by
  by_contra! n
  have hx := hy.trans_lt n
  have t := tendsto_pow_const_mul_const_pow_of_lt_one d
    (div_nonneg hy hx.le) ((div_lt_one hx).mpr n)
  obtain ⟨k,hk,h1⟩ := ((t.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2^d by positivity))).and (eventually_ge_atTop 1)).exists
  change (k:ℝ)^d * (y/x)^k < 1/2^d at hk
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have hle := pow_le_pow_left₀ (show (0:ℝ) ≤ k+1 by positivity)
    (show (k:ℝ)+1 ≤ 2*k by
      have : (1:ℝ) ≤ k := by exact_mod_cast h1
      linarith) d
  rw [mul_pow] at hle
  linarith only [hk,(h k).trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hy _))]

theorem forward (h : GreenAll) : AllWeights := by
  intro D _ _ w b hw hb hp
  exact remove_loss (Fintype.card D*15) (score_nonneg hw)
    fun k => finite_loss hw hb hp k (fun d => h _ _)
#print axioms forward

def mix (f g : G → ℝ) (e : E) (z : G) := if e.2=1 then f z else g z

def TwoWeights : Prop := ∀ (D : Type) [AddCommGroup D] [Fintype D]
    (f g b : D → ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ b x) →
    (∀ x, b x^3 = f x * g x^2) → (∑ x, b x)^15 ≤ score (mix f g)

lemma mix_prod (f g : G → ℝ) (x : G) :
    (∏ e, mix f g e x) = (f x * g x^2)^5 := by
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three,mix]
  simp [show (2 : Fin 3) ≠ 1 by decide, prod_const, I]
  ring

theorem specialize (h : AllWeights) : TwoWeights := by
  intro D _ _ f g b hf hg hb hq
  apply h _ _ _ _ hb
  · intro x
    rw [mix_prod, ← hq, ← pow_mul]
  · intro e x
    unfold mix
    split <;> [exact hf x;exact hg x]

def bits (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

lemma bit_total (A : Finset G) : (∑ x, bits A x) = A.card := by
  simp [bits]

lemma bit_score (A : Finset G) :
    score (mix (bits A) (bits A)) = (Fintype.card G : ℝ)^5 * labelledCount A := by
  rw [score, count,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  simp [mix,bits,prod_boole,valid]

theorem back (h : TwoWeights) : GreenAll := by
  intro D _ _ A
  have b : ∀ x, 0 ≤ bits A x := by intro x; unfold bits; split <;> norm_num
  have he := h _ _ _ _ b b b (fun x => by ring)
  rw [bit_total,bit_score] at he
  exact_mod_cast he

theorem iff_all : GreenAll ↔ AllWeights := ⟨forward,fun h => back (specialize h)⟩
theorem iff_two : GreenAll ↔ TwoWeights := ⟨fun h => specialize (forward h),back⟩
#print axioms iff_all
#print axioms iff_two

/-- A numerical gap at finite tensor length already certifies a genuine set. -/
theorem witness {w : E → G → ℝ} {b : G → ℝ} (hw : ∀ e x, 0 ≤ w e x)
    (hb : ∀ x, 0 ≤ b x) (hp : ∀ x, b x^15 = ∏ e, w e x)
    (k : ℕ) (bad : ((k:ℝ)+1)^(Fintype.card G*15) * (score w)^k < ((∑ x, b x)^15)^k) :
    ∃ d : G → Fin (k+1), Fintype.card (Fin k → G)^5 * labelledCount (layer k d)
      < (layer k d).card^15 := by
  by_contra! h
  exact bad.not_ge (finite_loss hw hb hp k h)

theorem some_witness {w : E → G → ℝ} {b : G → ℝ} (hw : ∀ e x, 0 ≤ w e x)
    (hb : ∀ x, 0 ≤ b x) (hp : ∀ x, b x^15 = ∏ e, w e x)
    (bad : score w < (∑ x, b x)^15) :
    ∃ (k : ℕ) (d : G → Fin (k+1)), Fintype.card (Fin k → G)^5 * labelledCount (layer k d)
      < (layer k d).card^15 := by
  by_contra! h
  exact bad.not_ge (remove_loss (Fintype.card G*15) (score_nonneg hw)
    fun k => finite_loss hw hb hp k (h k))
#print axioms witness
#print axioms some_witness
end G12.EdgeDual

