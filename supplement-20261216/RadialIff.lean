import RadialFinner
namespace G12.Radial
open Finset Module G12.GraphReduction G12.Finite
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [Fintype K] [NeZero (2:K)]
def rows (R : E → K) (y : I → V K) (i : I) : Finset (V K) :=
  univ.filter fun x => ∀ j : Fin 3, Q (x+y (col (i,j))) = R (i,j)
lemma fixed_eq (R : E → K) (y : I → V K) :
    (∑ x : I → V K, if Q ∘ lab (x,y) = R then 1 else 0 : ℕ) =
      ∏ i, #(rows R y i) := by
  rw [← card_filter,← Fintype.card_piFinset]
  apply congrArg Finset.card
  ext x
  simp [Fintype.mem_piFinset,rows,funext_iff,lab,Prod.forall]

def wr (R : E → K) (i : I) : Fin 3 → K := fun j => R (i,j)
def wr3 (R : E → K) : Fin 3 → K := ![R (3,2),R (3,0),R (3,1)]
def wr4 (R : E → K) : Fin 3 → K := ![R (4,1),R (4,2),R (4,0)]

lemma convStar (a b c : V K) (r : Fin 3 → K) (x : V K) :
    x ∈ star ![a,b,c] r ↔ Q (x+a) = r 0 ∧ Q (x+b) = r 1 ∧ Q (x+c) = r 2 := by
  have all3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    constructor
    · exact fun h => ⟨h 0,h 1,h 2⟩
    · intro h i; fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  simp only [star,mem_filter,mem_univ,true_and,all3,add_comm x]
  rfl
lemma convRow (R : E → K) (y : I → V K) (i : I) (x : V K) :
    x ∈ rows R y i ↔ Q (x+y i) = R (i,0) ∧ Q (x+y (i+1)) = R (i,1) ∧
      Q (x+y (i+2)) = R (i,2) := by
  simp only [rows,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    exact ⟨by simpa [col] using h 0,h 1,h 2⟩
  · intro h i; fin_cases i
    · simpa [col] using h.1
    · exact h.2.1
    · exact h.2.2

lemma match_wr (R : E → K) (y : I → V K) (i : I) :
    #(rows R y i) = wt (wr R i) (y i) (y (i+1)) (y (i+2)) := by
  apply congrArg Finset.card
  ext x
  rw [convRow,convStar]
  rfl

lemma match_wrap (R : E → K) (y : I → V K) :
    ∏ i, #(rows R y i) =
      wt (wr R 0) (y 0) (y 1) (y 2) * wt (wr R 1) (y 1) (y 2) (y 3) *
      wt (wr R 2) (y 2) (y 3) (y 4) * wt (wr3 R) (y 0) (y 3) (y 4) *
      wt (wr4 R) (y 0) (y 1) (y 4) := by
  have h3 : #(rows R y 3) = wt (wr3 R) (y 0) (y 3) (y 4) := by
    apply congrArg Finset.card
    ext x
    rw [convRow,convStar]
    change (_ ∧ _ ∧ _) ↔ Q (x+y 0) = R (3,2) ∧ Q (x+y 3) = R (3,0) ∧ Q (x+y 4) = R (3,1)
    exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩
  have h4 : #(rows R y 4) = wt (wr4 R) (y 0) (y 1) (y 4) := by
    apply congrArg Finset.card
    ext x
    rw [convRow,convStar]
    exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩
  rw [show (univ : Finset I) = {0,1,2,3,4} by decide]
  simp only [prod_insert (show (0:I) ∉ ({1,2,3,4} : Finset I) by decide),
    prod_insert (show (1:I) ∉ ({2,3,4} : Finset I) by decide),
    prod_insert (show (2:I) ∉ ({3,4} : Finset I) by decide),
    prod_insert (show (3:I) ∉ ({4} : Finset I) by decide),
    prod_singleton,h3,h4,←mul_assoc]
  rw [match_wr R y 0,match_wr R y 1,match_wr R y 2]
  rfl

theorem fiber (R : E → K) :
    #{s : Grid (V K) | Q ∘ lab s = R} ≤ 3125*q K^15 := by
  rw [card_filter,Fintype.sum_prod_type,sum_comm]
  simp_rw [fixed_eq,match_wrap]
  rw [←Equiv.sum_comp (five (G:=V K)).symm]
  simp only [Green.Five,Fintype.sum_prod_type]
  exact wt_finner _ _ _ _ _

#print axioms fiber

variable {G : Type} [AddCommGroup G] [Fintype G]
def score (θ : K → G) := graph (θ ∘ Q)

lemma point (θ : K → G) (A : Finset G) (hA : ∀ u, θ u ∈ A)
    (M : ℕ) (hM : ∀ a, #{x : K | θ x = a} ≤ M) (t : Grid G) :
    (∑ s : Grid (V K), if lab t = (θ ∘ Q) ∘ lab s then 1 else 0 : ℕ) ≤
      3125 * q K ^15 * M^15 * (if valid A t then 1 else 0) := by
  let S := univ.filter fun s : Grid (V K) => lab t = (θ ∘ Q) ∘ lab s
  rw [←card_filter]
  by_cases ht : valid A t
  · rw [if_pos ht,mul_one]
    let T := Fintype.piFinset fun e : E => univ.filter fun x : K => θ x = lab t e
    have hm (s) (hs : s ∈ S) : Q ∘ lab s ∈ T := Fintype.mem_piFinset.mpr
      (fun e => mem_filter.mpr ⟨mem_univ _,(congrFun (mem_filter.mp hs).2 e).symm⟩)
    have hf := card_le_mul_card_image_of_maps_to (f:=fun s => Q ∘ lab s) hm
      (3125*q K^15) (by
        intro R _
        apply le_trans _ (fiber R)
        apply card_le_card
        exact fun _ hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩)
    apply hf.trans
    apply Nat.mul_le_mul_left
    unfold T
    rw [Fintype.card_piFinset]
    have e := prod_le_prod (s:=univ) (fun j _ => Nat.zero_le _) (fun j _ => hM (lab t j))
    rw [prod_const,card_univ] at e
    exact e
  · rw [if_neg ht,mul_zero]
    have he : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro s hs
      exact ht (fun e => by rw [(mem_filter.mp hs).2]; exact hA _)
    exact (show #S ≤ 0 by rw [he,card_empty])

lemma upper (θ : K → G) (A : Finset G) (hA : ∀ u, θ u ∈ A)
    (M : ℕ) (hM : ∀ a, #{x : K | θ x = a} ≤ M) :
    labelledCount (score θ) ≤ 3125 * q K ^15 * M^15 * labelledCount A := by
  rw [score,lifted_total,count,mul_sum]
  unfold lifted
  rw [sum_comm]
  exact sum_le_sum fun t _ => point θ A hA M hM t

theorem pullback (θ : K → G) (A : Finset G) (hA : ∀ u, θ u ∈ A)
    (M : ℕ) (hM : ∀ a, #{x : K | θ x = a} ≤ M) (hB : M * A.card ≤ 2 * q K)
    (b : ℕ) (hl : (score θ).card ^15 ≤ b *
      (Fintype.card (V K × G) ^5 * labelledCount (score θ))) :
    A.card ^15 ≤ (b * (3125 * 2^15)) * (Fintype.card G ^5 * labelledCount A) := by
  have hu := upper θ A hA M hM
  rw [show (score θ).card = Fintype.card (V K) from graph_card _, Fintype.card_prod,sizeV] at hl
  have hl' := Nat.mul_le_mul_right (A.card^15) (hl.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)))
  have hh := Nat.mul_le_mul_left
    (b * q K ^30 * Fintype.card G ^5 * 3125 * labelledCount A) (Nat.pow_le_pow_left hB 15)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (q K^3)^15 by unfold q; positivity)
  apply hl'.trans
  convert hh using 1 <;> ring

#print axioms pullback

variable {p : ℕ} [Fact p.Prime]

def table (A : Finset G) (ha : A.Nonempty) (e : Fin A.card ≃ ↥A) (x : ZMod p) : G :=
  (e ⟨x.val % A.card,Nat.mod_lt _ (card_pos.mpr ha)⟩).val

lemma table_fiber (A : Finset G) (ha : A.Nonempty) (e : Fin A.card ≃ ↥A) (a : G) :
    #{x : ZMod p | table A ha e x = a} ≤ p / A.card + 1 := by
  have f (x : ZMod p) (_hx : x ∈ (univ.filter fun x : ZMod p => table A ha e x = a)) :
      x.val / A.card ∈ range (p / A.card + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.val_lt.le))
  rw [←card_range (p/A.card+1)]
  apply card_le_card_of_injOn (fun x : ZMod p => x.val / A.card) f
  intro x hx y hy he
  have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hr : x.val % A.card = y.val % A.card :=
    congrArg Fin.val (e.injective (Subtype.ext hxy))
  change x.val / A.card = y.val / A.card at he
  apply ZMod.val_injective
  rw [← Nat.mod_add_div x.val A.card,hr,he,Nat.mod_add_div]

def RadialTests : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G)
    (ha : A.Nonempty), ∃ (p : ℕ) (_ : Fact p.Prime), 2 < p ∧ A.card ≤ p ∧
      ∃ e : Fin A.card ≃ ↥A, (score (table (p:=p) A ha e)).card ^15 ≤ b *
        (Fintype.card (V (ZMod p) × G) ^5 * labelledCount (score (table (p:=p) A ha e)))

theorem radial_to_green (h : RadialTests) : G12.Critical.GreenAll := by
  obtain ⟨b,_,hb⟩ := h
  apply G12.Critical.tensor_exact (b:=b*(3125*2^15))
  intro G _ _ A
  by_cases ha : A.Nonempty
  · obtain ⟨p,fp,hp,hm,e,he⟩ := hb G A ha
    haveI : NeZero (2:ZMod p) := ⟨by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) hd)) hp⟩
    apply pullback (table (p:=p) A ha e) A (fun _ => Subtype.property _)
      (p / A.card + 1) (table_fiber A ha e) _ b he
    rw [q,ZMod.card,add_mul,one_mul]
    have := Nat.div_mul_le_self p A.card
    omega
  rw [not_nonempty_iff_eq_empty.mp ha]
  simp

theorem green_to_radial (h : G12.Critical.GreenAll) : RadialTests := by
  refine ⟨1,by decide,?_⟩
  intro G _ _ A ha
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (A.card+3)
  haveI fp : Fact p.Prime := ⟨hq⟩
  let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine ⟨p,fp,by omega,by omega,e,?_⟩
  rw [one_mul]
  exact h _ _

theorem radial_iff : G12.Critical.GreenAll ↔ RadialTests :=
  ⟨green_to_radial,radial_to_green⟩

#print axioms radial_iff

end
end G12.Radial
