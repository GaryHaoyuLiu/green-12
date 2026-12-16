import Green

/- Integer normalization for Green #12: entries of T are N/m³ times
the binary rung compatibility matrix. All denominators are cleared first.
An empty subset is also covered by the resulting integer identity. -/
namespace G12.Rungs
open Green

variable {α β : Type}

/-- Sum over an explicit index list. -/
def sigma (I : List α) (f : α → Nat) : Nat := (I.map f).sum

theorem sigma_cons (x : α) (I : List α) (f : α → Nat) :
    sigma (x :: I) f = f x + sigma I f := by simp [sigma]

theorem sigma_cross (I : List α) (J : List β) (f : α × β → Nat) :
    sigma (cross I J) f = sigma I (fun x => sigma J (fun y => f (x,y))) := by
  induction I with
  | nil => simp [sigma,cross]
  | cons x I ih =>
    rw [sigma_cons, ← ih]
    simp [sigma, cross, List.map_map, Function.comp_def]

theorem sigma_mul (I : List α) (f : α → Nat) (c : Nat) :
    sigma I (fun i => f i * c) = sigma I f * c := by
  induction I with
  | nil => simp [sigma]
  | cons x I ih =>
    rw [sigma_cons, sigma_cons, ih, Nat.add_mul]

theorem mul_sigma (I : List α) (f : α → Nat) (c : Nat) :
    sigma I (fun i => c * f i) = c * sigma I f := by
  induction I with
  | nil => simp [sigma]
  | cons x I ih =>
    rw [sigma_cons, sigma_cons, ih, Nat.mul_add]

def ind (b : Bool) : Nat := if b then 1 else 0
theorem ind_and (b c : Bool) : ind (b && c) = ind b * ind c := by
  cases b <;> cases c <;> rfl

theorem sigma_ind (I : List α) (f : α → Bool) :
    sigma I (fun a => ind (f a)) = (I.filter f).length := by
  induction I with
  | nil => rfl
  | cons x I ih =>
    rw [sigma_cons, ih]
    cases h : f x <;> simp [h,ind,Nat.add_comm]

abbrev Kernel (α : Type) := α → α → Nat
def mm (I : List α) (M K : Kernel α) : Kernel α :=
  fun a b => sigma I (fun c => M a c * K c b)
def tr (I : List α) (M : Kernel α) := sigma I (fun a => M a a)
def fifth (I : List α) (M : Kernel α) :=
  tr I (mm I M (mm I M (mm I M (mm I M M))))

theorem fifth_expand (I : List α) (M : Kernel α) :
    fifth I M = sigma (five I) (fun z =>
      M z.1 z.2.1 * (M z.2.1 z.2.2.1 * (M z.2.2.1 z.2.2.2.1 *
        (M z.2.2.2.1 z.2.2.2.2 * M z.2.2.2.2 z.1)))) := by
  simp only [fifth, tr, mm, five, sigma_cross, mul_sigma]

theorem fifth_scale (I : List α) (M : Kernel α) (c : Nat) :
    fifth I (fun a b => c * M a b) = c^5 * fifth I M := by
  rw [fifth_expand, fifth_expand, ← mul_sigma]
  congr 1
  funext z
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl

def indices (R : α → α → Bool) (G : List α) := (cross G G).filter (rung R)
def compatibility (R : α → α → Bool) : Kernel (α × α) :=
  fun a b => ind (edge R a b)

theorem fifth_walks (R : α → α → Bool) (G : List α) :
    fifth (indices R G) (compatibility R) = (walks R G).length := by
  rw [fifth_expand]
  unfold walks
  rw [← sigma_ind]
  unfold indices
  congr 1
  funext z
  obtain ⟨a,b,c,d,e⟩ := z
  simp only [compatibility, closed, ind_and, Nat.mul_assoc]

theorem scaledTrace [DecidableEq α] (R : α → α → Bool) {G : List α} (hg : G.Nodup) :
    fifth (indices R G) (fun a b => G.length * compatibility R a b)
      = G.length^5 * (tuples R G).length := by
  rw [fifth_scale, fifth_walks, count_equiv R hg]

/-- The literal conjecture over an arbitrary finite group enumeration, with
m the size of its chosen subset, is exactly the denominator-cleared test. -/
theorem reduced [DecidableEq α] (R : α → α → Bool) {G : List α}
    (hg : G.Nodup) (m : Nat) :
    (m^3)^5 ≤ fifth (indices R G) (fun a b => G.length * compatibility R a b) ↔
        m^15 ≤ G.length^5 * (tuples R G).length := by
  rw [scaledTrace R hg, ← Nat.pow_mul]

#print axioms scaledTrace
#print axioms reduced
end G12.Rungs

