import G12.CriticalFamily
namespace G12.Critical
open Finset G12.GraphReduction Module
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]


variable {D G : Type} [AddCommGroup D] [AddCommGroup G] [Fintype D] [Fintype G]
def tags (s : Grid D) := univ.image (lab s)

lemma tags_mem (s : Grid D) (d : D) (h : d ∈ tags s) : ∃ e : E, lab s e=d := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp h
  exact ⟨e,rfl⟩

variable [DecidableEq D]
lemma match_bound (s : Grid D) (u : Grid G) :
    Fintype.card G ^ M s * (∑ f : D → G, if lab u = f ∘ lab s then 1 else 0 : ℕ) ≤
    if agrees (pat s) u then Fintype.card G ^ Fintype.card D else 0 := by
  by_cases ha : agrees (pat s) u
  · rw [if_pos ha]
    let S := tags s
    let upd : (S → G) × {f : D → G // lab u = f ∘ lab s} → (D → G) :=
      fun x d => if h : d ∈ S then x.1 ⟨d,h⟩ else x.2.val d
    have hinj : Function.Injective upd := by
      rintro ⟨a,f⟩ ⟨b,g⟩ h
      apply Prod.ext
      · funext d
        simpa only [upd,dif_pos d.property] using congrFun h d.val
      · apply Subtype.ext
        funext d
        by_cases hd : d ∈ S
        · obtain ⟨e,rfl⟩ := tags_mem _ _ hd
          exact congrFun (f.property.symm.trans g.property) e
        · simpa only [upd,dif_neg hd] using congrFun h d
    have h := Fintype.card_le_of_injective upd hinj
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_fun] at h
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype]
    exact h
  · have hn (f : D → G) : lab u ≠ f ∘ lab s := by
      intro he
      apply ha
      intro a b hab
      rw [he,Function.comp_apply, Function.comp_apply,(pat_eq _ _ _).mp hab]
    simp [ha,hn]

theorem lift_bound (s : Grid D) :
    Fintype.card G ^ M s * (∑ f : D → G, lifted f s) ≤
      Fintype.card (Family (pat s) G) * Fintype.card G ^ Fintype.card D := by
  unfold lifted
  rw [sum_comm,mul_sum]
  apply (sum_le_sum (s:=univ) fun u _ => match_bound s u).trans
  rw [← sum_filter, sum_const,nsmul_eq_mul,Nat.cast_id,← Fintype.card_subtype]

lemma size (n : ℕ) : Fintype.card (H n) = 3^n := by
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card K = 3 from ZMod.card 3]

def exceptional (s : Grid D) := good s ∧ ¬Function.Injective (lab s)
def block (P : Pat) (D : Type) [AddCommGroup D] [Fintype D] :=
  (univ : Finset (Grid D)).filter fun s => exceptional s ∧ pat s = P

lemma block_size (P : Pat) (n : ℕ) : (block P (H n)).card ≤ (3 ^ dim P)^n := by
  apply le_trans _ (family_bound P n)
  change _ ≤ Fintype.card {s : Grid (H n) // agrees P s}
  rw [Fintype.card_subtype]
  apply card_le_card
  intro s h
  have hp := (mem_filter.mp h).2.2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← hp]
  exact fun a b => (pat_eq s a b).mp

lemma scaled (n j r m : ℕ) (h : 5*r < 20 + 2*m) (hm : m ≤ 15) :
    3^n * (3^(2*n))^5 * (3^r)^(3*n+j) * (3^r)^(2*n) ≤
      (3^(3*n+j))^10 * (3^(2*n))^m := by
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0<3)
  have hr : r ≤ 10 := by omega
  have e := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  have f := Nat.mul_le_mul_right j hr
  linarith only [e,f]

#print axioms lift_bound
#print axioms scaled

lemma point_scalar {a b c u v z k t : ℕ} (hz : 0 < z)
    (h : z * t ≤ k * v) (h' : a * b * c * k ≤ u * z) :
    c * (a * b * t) ≤ u * v := by
  apply Nat.le_of_mul_le_mul_left _ hz
  have e := Nat.mul_le_mul_left (a*b*c) h
  have e' := Nat.mul_le_mul_right v h'
  refine le_trans (le_of_eq ?_) (le_trans e (le_trans (le_of_eq ?_) (le_trans e' (le_of_eq ?_))))
  all_goals ac_rfl

set_option maxHeartbeats 800000 in
lemma point_bound (n j : ℕ) (s : Grid (H (3*n+j))) (h : exceptional s) :
    (3^dim (pat s))^(3*n+j) * (3^n * Fintype.card (H (2*n))^5 *
    (∑ g : H (3*n+j) → H (2*n), lifted g s)) ≤
      Fintype.card (H (3*n+j))^10 *
        Fintype.card (H (2*n)) ^ Fintype.card (H (3*n+j)) := by
  have e := proper_dim s h.1 h.2
  have hc := (M_lt s h.2).le
  have hl := (lift_bound (G:=H (2*n)) s).trans
    (Nat.mul_le_mul_right _ (family_bound (pat s) (2*n)))
  have hh := scaled n j _ _ e hc
  rw [← size (2*n),← size (3*n+j)] at hh
  exact point_scalar (pow_pos (Fintype.card_pos (α:=H (2*n))) _) hl hh

lemma block_bound (n j : ℕ) (P : Pat) :
    3^n * Fintype.card (H (2*n))^5 *
      (∑ s ∈ block P (H (3*n+j)), ∑ g : H (3*n+j) → H (2*n), lifted g s) ≤
      Fintype.card (H (3*n+j))^10 *
        Fintype.card (H (2*n)) ^ Fintype.card (H (3*n+j)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (3^dim P)^(3*n+j) by positivity)
  rw [mul_sum,mul_sum]
  apply le_trans _ (Nat.mul_le_mul_right _ (block_size P (3*n+j)))
  rw [← Nat.cast_id (block P (H (3*n+j))).card,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  obtain ⟨h,rfl⟩ := (mem_filter.mp hs).2
  exact point_bound n j s h

theorem exceptional_bound (n j : ℕ) :
    3^n * Fintype.card (H (2*n))^5 *
      (∑ s : Grid (H (3*n+j)), if exceptional s then
        ∑ g : H (3*n+j) → H (2*n), lifted g s else 0) ≤
      Fintype.card Pat * (Fintype.card (H (3*n+j))^10 *
        Fintype.card (H (2*n)) ^ Fintype.card (H (3*n+j))) := by
  have h := sum_le_sum (s:=univ) fun P _ => block_bound n j P
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,← mul_sum] at h
  rw [← sum_filter,← sum_fiberwise _ pat]
  simp only [filter_filter]
  exact h

#print axioms exceptional_bound
end
end G12.Critical

