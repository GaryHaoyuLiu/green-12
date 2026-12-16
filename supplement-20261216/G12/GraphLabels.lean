import G12.Count
/- Green 12: ordered labels on a product group, and the connectedness bound.
   Here the column displacement is 0,1,2 exactly as in the frozen problem. -/
namespace G12.GraphReduction
open Finset G12.Finite
open scoped Classical
noncomputable section
abbrev I := Fin 5
abbrev E := I × Fin 3
abbrev Grid (G : Type) := (I → G) × (I → G)
def col (e : E) : I := e.1 + e.2.castLE (by decide : 3 ≤ 5)
variable {G H : Type}

def five : (I → G) ≃ Green.Five G where
  toFun f := (f 0,f 1,f 2,f 3,f 4)
  invFun y := ![y.1,y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2]
  left_inv f := by
    funext i
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide +kernel
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rfl
  right_inv _ := rfl

def asTuple : Grid G ≃ Green.Tuple G := Equiv.prodCongr five five

def join : Grid H × Grid G ≃ Grid (H × G) where
  toFun p := (fun i => (p.1.1 i,p.2.1 i), fun i => (p.1.2 i,p.2.2 i))
  invFun q := ((fun i => (q.1 i).1, fun i => (q.2 i).1),
    (fun i => (q.1 i).2, fun i => (q.2 i).2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem grid_size (G : Type) [Fintype G] : Fintype.card (Grid G) = Fintype.card G ^ 10 := by
  rw [Fintype.card_prod,Fintype.card_fun,← pow_add]
  rfl

variable [AddCommGroup G] [AddCommGroup H]
def lab (p : Grid G) (e : E) : G := p.1 e.1 + p.2 (col e)
def valid (A : Finset G) (p : Grid G) : Prop := ∀ e, lab p e ∈ A

theorem valid_iff (A : Finset G) (p : Grid G) :
    Green.valid (rel A) (asTuple p) = true ↔ valid A p := by
  simp only [Green.valid,
    Bool.and_eq_true,rel,decide_eq_true_eq]
  unfold valid
  rw [Prod.forall]
  have u (P : I → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
    constructor
    · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4⟩
    rintro ⟨h₀,h₁,h₂,h₃,h₄⟩ i
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide +kernel
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> assumption
  have v (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    constructor
    · exact fun h => ⟨h 0,h 1,h 2⟩
    rintro ⟨h₀,h₁,h₂⟩ i
    have hi : i=0 ∨ i=1 ∨ i=2 := by revert i; decide +kernel
    rcases hi with rfl|rfl|rfl <;> assumption
  simp only [u,v,and_assoc]
  rfl

variable [Fintype G] [Fintype H]

theorem count (A : Finset G) :
    labelledCount A = ∑ p : Grid G, if valid A p then 1 else 0 := by
  unfold labelledCount
  have e : (∑ t : Green.Tuple G, if Green.valid (rel A) t = true then 1 else 0 : ℕ)
      = #{t : Green.Tuple G | Green.valid (rel A) t = true} := by rw [← sum_filter]; simp
  rw [← e]
  exact (Fintype.sum_equiv asTuple _ _ (fun p => by simp only [valid_iff])).symm

omit [Fintype G] in
theorem recover {p q : Grid G} (h : lab p = lab q) (h₀ : p.1 0 = q.1 0) : p=q := by
  have hc (i : I) (hi : p.1 i = q.1 i) : p.2 i = q.2 i := by
    have hd : p.1 i + p.2 i = q.1 i + q.2 i := by
      simpa [lab,col] using congrFun h (i,0)
    rw [hi] at hd
    exact add_left_cancel hd
  have step (i : I) (hi : p.1 i = q.1 i) : p.1 (i+1) = q.1 (i+1) := by
    have hf : p.1 i + p.2 (i+1) = q.1 i + q.2 (i+1) := congrFun h (i,1)
    rw [hi] at hf
    have hd : p.1 (i+1) + p.2 (i+1) = q.1 (i+1) + q.2 (i+1) := by
      simpa [lab,col] using congrFun h (i+1,0)
    rw [add_left_cancel hf] at hd
    exact add_right_cancel hd
  have h1 : p.1 1=q.1 1 := step 0 h₀
  have h2 : p.1 2=q.1 2 := step 1 h1
  have h3 : p.1 3=q.1 3 := step 2 h2
  have h4 : p.1 4=q.1 4 := step 3 h3
  have he (i : I) : p.1 i=q.1 i := by
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide +kernel
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact Prod.ext (funext he) (funext (fun i => hc i (he i)))

theorem connected (b : E → G) :
    (∑ p : Grid G, if lab p = b then 1 else 0 : ℕ) ≤ Fintype.card G := by
  let a : {p : Grid G // lab p = b} → G := fun p => p.val.1 0
  have h : Function.Injective a := by
    intro p q h
    exact Subtype.ext (recover (p.property.trans q.property.symm) h)
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype]
  exact Fintype.card_le_of_injective _ h

#print axioms count
#print axioms connected

def rank (e : E) : ℕ := e.1.val * 3 + e.2.val
def pairs : Finset (E × E) := univ.filter fun p => rank p.1 < rank p.2

lemma rank_inj : Function.Injective rank := by
  intro e f
  exact (show ∀ e f : E, rank e = rank f → e=f by decide +kernel) e f

set_option maxHeartbeats 4000000 in
lemma pairs_card : pairs.card = 105 := by decide +kernel

omit [Fintype H] in
lemma perturb (e f : E) (h : e ≠ f) :
    ∃ b : H → Grid H, ∀ t, lab (b t) e = t ∧ lab (b t) f = 0 := by
  by_cases he : e.1=f.1
  · have hf : col f ≠ col e := by
      have hc : ∀ a b : E, a.1=b.1 → col a=col b → a=b := by decide +kernel
      exact fun q => h (hc _ _ he q.symm)
    exact ⟨fun t => (0,Pi.single (col e) t), fun t => by simp [lab,hf]⟩
  · exact ⟨fun t => (Pi.single e.1 t,0), fun t => by simp [lab,Ne.symm he]⟩

theorem pair_collision (e f : E) (h : e ≠ f) :
    Fintype.card H * (∑ p : Grid H, if lab p e = lab p f then 1 else 0 : ℕ) ≤
    Fintype.card H ^10 := by
  obtain ⟨b,hb⟩ := perturb (H:=H) e f h
  let C := {p : Grid H // lab p e = lab p f}
  let enc := fun p : H × C => p.2.val + b p.1
  have value (p : H × C) : lab (enc p) e - lab (enc p) f = p.1 := by
    have add (a b : Grid H) (i : E) : lab (a+b) i = lab a i + lab b i := by
      simp [lab]; abel
    unfold enc
    rw [add, add, p.2.property, (hb _).1, (hb _).2, add_zero,add_sub_cancel_left]
  have he : Function.Injective enc := by
    rintro ⟨s,p⟩ ⟨t,q⟩ hl
    have e₀ : s=t := (value (s,p)).symm.trans (by rw [hl]; exact value _)
    subst t
    have e₁ : p.val+b s=q.val+b s := hl
    rw [show p=q from Subtype.ext (add_right_cancel e₁)]
  have hc := Fintype.card_le_of_injective enc he
  rw [Fintype.card_prod,grid_size] at hc
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← Fintype.card_subtype]
  exact hc

theorem collisions (H : Type) [AddCommGroup H] [Fintype H] :
    Fintype.card H * (∑ p : Grid H, if Function.Injective (lab p) then 0 else 1 : ℕ)
    ≤ 105 * Fintype.card H ^ 10 := by
  have cover (p : Grid H) : (if Function.Injective (lab p) then 0 else 1 : ℕ) ≤
      ∑ z ∈ pairs, if lab p z.1=lab p z.2 then 1 else 0 := by
    split
    · exact Nat.zero_le _
    · next h =>
      unfold Function.Injective at h
      push Not at h
      obtain ⟨e,f,h₁,h₂⟩ := h
      have ex : ∃ z ∈ pairs, lab p z.1 = lab p z.2 := by
        rcases lt_or_gt_of_ne (rank_inj.ne h₂) with hl|hl
        · exact ⟨(e,f),by simp [pairs,hl],h₁⟩
        · exact ⟨(f,e),by simp [pairs,hl],h₁.symm⟩
      obtain ⟨z,hz,hq⟩ := ex
      apply le_trans _ (single_le_sum (f:=fun z : E × E => if lab p z.1=lab p z.2 then 1 else 0)
        (fun _ _ => Nat.zero_le _) hz)
      exact (if_pos hq).symm.le
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum (fun p _ => cover p)))
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ _z ∈ pairs, Fintype.card H ^10 := by
      apply sum_le_sum
      intro z hz
      have he := (mem_filter.mp hz).2
      exact pair_collision _ _ (fun e => (ne_of_lt he) (congrArg rank e))
    _ = _ := by rw [sum_const,pairs_card,nsmul_eq_mul]; rfl

#print axioms collisions
end
end G12.GraphReduction

