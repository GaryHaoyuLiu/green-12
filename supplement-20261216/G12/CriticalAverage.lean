import G12.CriticalSample
namespace G12.Critical
open Finset G12.GraphReduction G12.Finite Module
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]


variable {D G : Type} [AddCommGroup D] [AddCommGroup G] [Fintype D] [Fintype G]

variable {B : Type} [AddCommGroup B] [Fintype B]

def trim (f : D → G) : ℕ := ∑ s : Grid D, if good s then lifted f s else 0

lemma lift_prod (f : D → G) (g : D → B) (s : Grid D) :
    lifted (fun d => (f d,g d)) s = lifted f s * lifted g s := by
  have he (a : Grid G) (b : Grid B) :
      lab (join (a,b)) = (fun d => (f d,g d)) ∘ lab s ↔
        lab a = f ∘ lab s ∧ lab b = g ∘ lab s := by
    constructor
    · intro h
      exact ⟨funext fun e => congrArg Prod.fst (congrFun h e),
        funext fun e => congrArg Prod.snd (congrFun h e)⟩
    · rintro ⟨h₁,h₂⟩
      exact funext fun e => Prod.ext (congrFun h₁ e) (congrFun h₂ e)
  unfold lifted
  rw [← Equiv.sum_comp (join (H:=G) (G:=B)),Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [he]
  by_cases ha : lab a = f ∘ lab s <;> simp [ha]

lemma complete_exact (s : Grid D) (hs : Function.Injective (lab s)) :
    Fintype.card B ^15 * (∑ g : D → B, lifted g s) =
      Fintype.card B ^ Fintype.card D * Fintype.card B ^10 := by
  unfold lifted
  rw [sum_comm,mul_sum]
  have hi (u : Grid B) : Fintype.card B ^15 *
      (∑ g : D → B, if lab u = g ∘ lab s then 1 else 0 : ℕ) =
      Fintype.card B ^ Fintype.card D := by
    simpa only [show ∀ g : D → B, lab u = g ∘ lab s ↔ g ∘ lab s = lab u from fun _ => eq_comm] using independent (lab s) hs (lab u)
  simp only [hi,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,grid_size]
  exact mul_comm _ _

lemma uniform_good (A : Finset G) (s : Grid D) (hs : Function.Injective (lab s)) :
    A.card ^15 * Fintype.card B ^5 *
    ((∑ f : D → ↥A, lifted (Subtype.val ∘ f) s) * (∑ g : D → B, lifted g s)) =
      A.card ^ Fintype.card D * labelledCount A * Fintype.card B ^ Fintype.card D := by
  have he := complete_exact (B:=B) s hs
  have he' : Fintype.card B ^5 * (∑ g : D → B, lifted g s) =
      Fintype.card B ^ Fintype.card D := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card B ^10 by positivity)
    rw [← mul_assoc,← pow_add, mul_comm _ (_ ^Fintype.card D)]
    exact he
  rw [mul_mul_mul_comm,sample_exact A s hs,he']

#print axioms uniform_good

def pair (A : Finset G) (f : D → ↥A) (g : D → B) : D → G × B := fun d => ((f d).val,g d)
def badterm (B : Type) [AddCommGroup B] [Fintype B] (s : Grid D) : ℕ :=
  if exceptional s then ∑ g : D → B, lifted g s else 0

lemma bound_s (A : Finset G) (s : Grid D) :
    A.card ^15 * Fintype.card B ^5 *
      (∑ f : D → ↥A, ∑ g : D → B, if good s then lifted (pair A f g) s else 0)
      ≤ A.card ^ Fintype.card D * labelledCount A * Fintype.card B ^ Fintype.card D +
        (A.card ^15 * Fintype.card B ^5 * (A.card ^ Fintype.card D * Fintype.card G)) * badterm B s := by
  by_cases hg : good s
  · have he (f : D → ↥A) (g : D → B) : lifted (pair A f g) s = lifted (Subtype.val ∘ f) s * lifted g s :=
      lift_prod (Subtype.val ∘ f) g s
    simp only [hg,if_true,he,← mul_sum,← sum_mul]
    by_cases h : Function.Injective (lab s)
    · exact le_add_right (uniform_good A s h).le
    apply le_add_left
    rw [badterm,if_pos (show exceptional s from ⟨hg,h⟩),mul_assoc (_ * _ ^5) (_ * Fintype.card G)]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    calc
      _ ≤ ∑ _f : D → ↥A, Fintype.card G := sum_le_sum fun f _ => connected _
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_id]
  · simp only [hg,if_false,sum_const_zero,mul_zero,Nat.zero_le]

lemma bound_all (A : Finset G) :
    A.card ^15 * Fintype.card B ^5 *
      (∑ f : D → ↥A, ∑ g : D → B, trim (pair A f g)) ≤
    Fintype.card D ^10 * (A.card ^ Fintype.card D * labelledCount A * Fintype.card B ^ Fintype.card D) +
      (A.card ^15 * Fintype.card B ^5 * (A.card ^ Fintype.card D * Fintype.card G)) *
      (∑ s : Grid D, badterm B s) := by
  have h := sum_le_sum (s:=univ) fun (s : Grid D) _ => bound_s (B:=B) A s
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,
    grid_size,← mul_sum,sum_comm] at h
  unfold trim
  simp_rw [sum_comm (s:=(univ:Finset (D → B))) (t:=(univ:Finset (Grid D)))]
  exact h
#print axioms bound_all

lemma badterm_eq [DecidableEq D] (s : Grid D) :
    badterm B s = if exceptional s then ∑ g : D → B, lifted g s else 0 := by
  unfold badterm
  congr 1
  congr 1
  ext f; simp

lemma exception (n j : ℕ) :
    3^n * Fintype.card (H (2*n))^5 *
      (∑ s : Grid (H (3*n+j)), badterm (H (2*n)) s) ≤
      Fintype.card Pat * (Fintype.card (H (3*n+j))^10 *
        Fintype.card (H (2*n)) ^ Fintype.card (H (3*n+j))) := by
  simp only [badterm_eq]
  exact exceptional_bound n j
#print axioms exception

def Lower (b : ℕ) (D B : Type) [AddCommGroup D] [Fintype D] [AddCommGroup B] [Fintype B] :=
  ∀ f : D → B, Fintype.card D ^10 ≤ b * (Fintype.card B)^5 * trim f

lemma lower_total (A : Finset G) (b : ℕ) (h : Lower b D (G × B)) :
    A.card ^ Fintype.card D * Fintype.card B ^ Fintype.card D * Fintype.card D ^10 ≤
      b * (Fintype.card G * Fintype.card B)^5 *
        (∑ f : D → ↥A, ∑ g : D → B, trim (pair A f g)) := by
  have he := sum_le_sum (s:=univ) fun (f : D → ↥A) _ =>
    sum_le_sum (s:=univ) fun (g : D → B) _ => h (pair A f g)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_prod,← mul_sum] at he
  rw [mul_assoc]
  exact he

lemma combine {a m p q z b n l t f r : ℕ} (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (h₁ : a*q^p*p^10 ≤ b*(n*q)^5*t)
    (h₂ : m^15*q^5*t ≤ p^10*(a*l*q^p) + m^15*q^5*(a*n)*f)
    (h₃ : z*q^5*f ≤ r*(p^10*q^p)) :
    z*m^15 ≤ z*(b*n^5*l) + b*r*n^6*m^15 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<a*q^p*p^10 by positivity)
  rw [mul_pow] at h₁
  have e₁ := Nat.mul_le_mul_left (z*m^15) h₁
  have e₂ := Nat.mul_le_mul_left (z*b*n^5) h₂
  have e₃ := Nat.mul_le_mul_left (b*n^6*m^15*a) h₃
  linarith only [e₁,e₂,e₃]

theorem estimate (n j b : ℕ) (A : Finset G) (ha : A.Nonempty)
    (h : Lower b (H (3*n+j)) (G × H (2*n))) :
    3^n * A.card^15 ≤ 3^n * (b * Fintype.card G ^5 * labelledCount A) +
      b * Fintype.card Pat * Fintype.card G ^6 * A.card^15 :=
  combine (pow_pos (card_pos.mpr ha) _) Fintype.card_pos Fintype.card_pos
    (lower_total A b h) (bound_all A) (exception n j)

#print axioms estimate
end
end G12.Critical

