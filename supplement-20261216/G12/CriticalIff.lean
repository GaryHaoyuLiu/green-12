import G12.CriticalAverage
namespace G12.Critical
open Finset G12.GraphReduction G12.Finite Module
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option linter.unusedSectionVars false

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]


variable {D G : Type} [AddCommGroup D] [AddCommGroup G] [Fintype D] [Fintype G]

variable {B : Type} [AddCommGroup B] [Fintype B]


def GreenAll : Prop := ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
    A.card ^15 ≤ Fintype.card G ^5 * labelledCount A

def Window (N j : ℕ) : Prop := 4*N^3 ≤ (3^j)^2 ∧ (3^j)^2 ≤ 36*N^3

def CriticalGraphs : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G],
    ∀ m : ℕ, ∃ n j : ℕ, m ≤ n ∧ Window (Fintype.card G) j ∧
      Lower b (H (3*n+j)) (G × H (2*n))

def Uniform (b : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
    A.card ^15 ≤ b * (Fintype.card G ^5 * labelledCount A)

lemma labelled_product (A : Finset G) (B' : Finset B) :
    labelledCount (A ×ˢ B') = labelledCount A * labelledCount B' := by
  have he (s : Grid G) (t : Grid B) : valid (A ×ˢ B') (join (s,t)) ↔ valid A s ∧ valid B' t := by
    constructor
    · intro h
      exact ⟨fun e => (mem_product.mp (h e)).1,fun e => (mem_product.mp (h e)).2⟩
    · exact fun h e => mem_product.mpr ⟨h.1 e,h.2 e⟩
  rw [count,← Equiv.sum_comp (join (H:=G) (G:=B)),Fintype.sum_prod_type,count,count,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [he]
  by_cases h : valid A s <;> simp [h]

lemma tensor {b : ℕ} (hb : Uniform b) (k : ℕ) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
    (A.card ^15)^(2^k) ≤ b * (Fintype.card G ^5 * labelledCount A)^(2^k) := by
  induction k with
  | zero =>
    intro G _ _ A
    simpa using hb G A
  | succ k ih =>
    intro G _ _ A
    have h := ih (G × G) (A ×ˢ A)
    rw [labelled_product, card_product, Fintype.card_prod, mul_pow _ _ 15,mul_pow _ _ 5,
      mul_mul_mul_comm (_^5) (_^5) _ _,← pow_two,← pow_two] at h
    rw [pow_succ' 2 k,pow_mul _ 2 (2^k),pow_mul _ 2 (2^k)]
    exact h

lemma bern (x y k : ℕ) (h : x<y) : (x+k)*x^k ≤ x*y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := Nat.mul_le_mul_right y ih
    have f := Nat.mul_le_mul_left ((x+k)*x^k) (Nat.succ_le_of_lt h)
    rw [pow_succ,pow_succ]
    linarith only [e,f,Nat.zero_le (k*x^k)]

theorem tensor_exact {b : ℕ} (hb : Uniform b) : GreenAll := by
  intro G _ _ A
  let x := Fintype.card G ^5 * labelledCount A
  by_contra! h
  have hx : 0 < x := by
    by_contra! hn
    have h' : x=0 := Nat.eq_zero_of_le_zero hn
    have h₀ : A.card ^15 ≤ b*x := hb G A
    rw [h',mul_zero] at h₀
    exact (Nat.not_lt_of_le h₀) ((Nat.zero_le _).trans_lt h)
  let k := b*x
  have e : (x+2^k)*x^(2^k) ≤ x*(b*x^(2^k)) :=
    (bern x _ (2^k) h).trans (Nat.mul_le_mul_left _ (tensor hb k G A))
  rw [← mul_assoc] at e
  have hh := Nat.le_of_mul_le_mul_right e (pow_pos hx _)
  have hk : b*x < 2^k := Nat.lt_two_pow_self
  rw [mul_comm x b] at hh
  omega

theorem critical_to_green (h : CriticalGraphs) : GreenAll := by
  obtain ⟨b,_,hb⟩ := h
  apply tensor_exact (b:=b)
  intro G _ _ A
  by_cases ha : A.Nonempty
  · let L := b * Fintype.card Pat * Fintype.card G ^6 * A.card^15
    obtain ⟨n,j,hn,_,hl⟩ := hb G L
    have e := estimate n j b A ha hl
    by_contra! h'
    have he : L < 3^n := lt_of_le_of_lt hn
      (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2≤3) n))
    have ht := Nat.mul_le_mul_left (3^n) (Nat.succ_le_of_lt h')
    rw [mul_assoc b (Fintype.card G ^5) (labelledCount A)] at e
    unfold L at he
    linarith only [e,he,ht]
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty]
  simp

#print axioms critical_to_green

lemma bad_count (D : Type) [AddCommGroup D] [Fintype D] :
    (∑ s : Grid D, if good s then 0 else 1 : ℕ) ≤ 2 * Fintype.card D ^6 := by
  let r : D × (I → D) → Grid D := fun t => (fun _ => t.1,t.2)
  let c : D × (I → D) → Grid D := fun t => (t.2,fun _ => t.1)
  have h : (univ.filter fun s : Grid D => ¬good s) ⊆ (univ.image r) ∪ (univ.image c) := by
    intro s hs
    have hn := (mem_filter.mp hs).2
    by_cases hr : ∀ i, s.1 i = s.1 0
    · exact mem_union_left _ (mem_image.mpr ⟨(s.1 0,s.2),mem_univ _,Prod.ext (funext fun i => (hr i).symm) rfl⟩)
    · push Not at hr
      obtain ⟨i,hi⟩ := hr
      have hc (j : I) : s.2 j = s.2 0 := by
        by_contra he
        exact hn ⟨⟨i,0,hi⟩, ⟨j,0,he⟩⟩
      exact mem_union_right _ (mem_image.mpr ⟨(s.2 0,s.1),mem_univ _,Prod.ext rfl (funext fun j => (hc j).symm)⟩)
  have he := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_univ,Fintype.card_prod,Fintype.card_fun, show Fintype.card I=5 from rfl] at he
  have eq (s : Grid D) : (if good s then 0 else 1 : ℕ) = if ¬good s then 1 else 0 := by simp
  simp_rw [eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  linarith only [he]

lemma trim_lower (f : D → B) : labelledCount (graph f) ≤
    trim f + 2*Fintype.card D ^6 * Fintype.card B := by
  have e (s : Grid D) : lifted f s ≤ (if good s then lifted f s else 0) +
      (if good s then 0 else 1) * Fintype.card B := by
    by_cases h : good s
    · simp [h]
    simp only [h,if_false,one_mul,zero_add]
    exact connected _
  have hh := sum_le_sum (s:=univ) fun s _ => e s
  rw [sum_add_distrib,← sum_mul] at hh
  rw [lifted_total]
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (bad_count D)) _)

lemma scalar_low {p t d : ℕ} (hp : 4*d^3 ≤ p^2)
    (h : p^10 ≤ d^5 * (t + 2*p^6*d)) : p^10 ≤ 2*d^5*t := by
  have e := Nat.mul_le_mul_left (p^6) (Nat.pow_le_pow_left hp 2)
  linarith only [e,h,Nat.zero_le (p^10)]

theorem uniform_lower (h : GreenAll) (hc : 4 * Fintype.card B ^3 ≤ Fintype.card D ^2) :
    Lower 2 D B := by
  intro f
  have e := h _ (graph f)
  rw [graph_card,Fintype.card_prod,mul_pow] at e
  have hp : 0 < Fintype.card D ^5 := by positivity
  have e' : Fintype.card D ^10 ≤ Fintype.card B ^5 * labelledCount (graph f) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← pow_add,← mul_assoc]
    exact e
  exact scalar_low hc (e'.trans (Nat.mul_le_mul_left _ (trim_lower _)))

lemma window_exists (N : ℕ) (h : 0<N) : ∃ j, Window N j := by
  have he : ∃ j : ℕ, 4*N^3 ≤ 9^j := by
    refine ⟨4*N^3,?_⟩
    exact (Nat.lt_two_pow_self (n:=4*N^3)).le.trans (Nat.pow_le_pow_left (by decide : 2≤9) _)
  let j := Nat.find he
  have h₁ : 4*N^3 ≤ 9^j := Nat.find_spec he
  have h₂ : 9^j ≤ 36*N^3 := by
    by_cases hj : j=0
    · rw [hj,pow_zero]
      exact Nat.succ_le_of_lt (by positivity)
    · have h' : 9^(j-1) < 4*N^3 :=
        Nat.lt_of_not_ge (Nat.find_min he (show j-1 < j by omega))
      rw [show j = j-1+1 by omega,pow_succ]
      linarith only [h',Nat.zero_le (N^3)]
  refine ⟨j,?_⟩
  unfold Window
  rw [← pow_mul,mul_comm j 2,pow_mul]
  exact ⟨h₁,h₂⟩

theorem green_to_critical (h : GreenAll) : CriticalGraphs := by
  refine ⟨2,by decide,?_⟩
  intro G _ _ m
  obtain ⟨j,hj⟩ := window_exists (Fintype.card G) Fintype.card_pos
  refine ⟨m,j,le_rfl,hj,uniform_lower h ?_⟩
  rw [Fintype.card_prod,size,size,mul_pow,pow_add,mul_pow,← pow_mul,← pow_mul,
    show 3*m*2=2*m*3 by ring]
  have e := Nat.mul_le_mul_right (3^(2*m*3)) hj.1
  linarith only [e]

theorem critical_iff : GreenAll ↔ CriticalGraphs :=
  ⟨green_to_critical,critical_to_green⟩

#print axioms critical_iff
end
end G12.Critical

