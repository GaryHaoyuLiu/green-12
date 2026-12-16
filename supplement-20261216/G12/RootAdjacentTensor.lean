import G12.RootAdjacentLift
import G12.RootMomentTensor
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.RootAdjacent
open G12.GraphReduction G12.RootMoment Finset
open scoped Classical
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

def four (A : Finset G) (s y v : G) : Finset G := (triple A s y).filter fun x => x+v ∈ A

lemma colPair_card (A : Finset G) (s y v : G) : colPair A s y v = (four A s y v).card := by
  let E : {x : ↥(overlap A s) // (x:G)+y ∈ A ∧ (x:G)+v ∈ A} ≃ ↥(four A s y v) :=
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr
      ⟨mem_filter.mpr ⟨x.val.property,x.property.1⟩,x.property.2⟩⟩
      invFun := fun z => ⟨⟨z.val,(mem_filter.mp (mem_filter.mp z.property).1).1⟩,
        (mem_filter.mp (mem_filter.mp z.property).1).2,(mem_filter.mp z.property).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  unfold colPair
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]

lemma four_mul (A : Finset G) (B : Finset H) (s y v : G × H) :
    four (A ×ˢ B) s y v = four A s.1 y.1 v.1 ×ˢ four B s.2 y.2 v.2 := by
  ext p
  simp only [four,triple_mul,mem_filter,mem_product,Prod.fst_add,Prod.snd_add]
  tauto

lemma colPair_mul (A : Finset G) (B : Finset H) (s y v : G×H) :
    colPair (A ×ˢ B) s y v = colPair A s.1 y.1 v.1 * colPair B s.2 y.2 v.2 := by
  simp only [colPair_card,four_mul,card_product,Nat.cast_mul]

lemma Wbit_mul (A : Finset G) (B : Finset H) (x y : G×H) :
    Wbit (A ×ˢ B) x y = Wbit A x.1 y.1 * Wbit B x.2 y.2 := by
  unfold Wbit
  by_cases hA : x.1+y.1∈A <;> by_cases hB : x.2+y.2∈B <;> simp [hA,hB]

def wTerm (A : Finset G) (s x y v : G) := colNum A s y * colPair A s y v * Wbit A x y * Wbit A x v
def wSum (A : Finset G) (s x y : G) := ∑ v, wTerm A s x y v

lemma term_mul (A : Finset G) (B : Finset H) (s x y v : G×H) :
    wTerm (A ×ˢ B) s x y v = wTerm A s.1 x.1 y.1 v.1 * wTerm B s.2 x.2 y.2 v.2 := by
  unfold wTerm
  rw [col_mul,colPair_mul,Wbit_mul,Wbit_mul]
  ring

lemma wSum_mul (A : Finset G) (B : Finset H) (s x y : G×H) :
    wSum (A ×ˢ B) s x y = wSum A s.1 x.1 y.1 * wSum B s.2 x.2 y.2 := by
  unfold wSum
  simp only [term_mul]
  exact sum_sep (fun v => wTerm A s.1 x.1 y.1 v) (fun v => wTerm B s.2 x.2 y.2 v)

lemma adjWord_mul (A : Finset G) (B : Finset H) (s x : G×H) :
    adjWord (A ×ˢ B) s x = adjWord A s.1 x.1 * adjWord B s.2 x.2 := by
  unfold adjWord
  rw [row_mul]
  by_cases ha : rowNum A s.1=0
  · simp [ha]
  by_cases hb : rowNum B s.2=0
  · simp [hb]
  · simp only [mul_eq_zero,ha,hb,or_self,if_false]
    change (∑ y, wSum (A ×ˢ B) s x y) =
       (∑ y, wSum A s.1 x.1 y) * (∑ y, wSum B s.2 x.2 y)
    simp only [wSum_mul]
    exact sum_sep (fun y => wSum A s.1 x.1 y) (fun y => wSum B s.2 x.2 y)

def adjEnergy (A : Finset G) : ℝ := ∑ s, ∑ x, adjWord A s x^2
def adjRatio (A : Finset G) : ℝ := (Fintype.card G:ℝ)^6 * adjEnergy A / (A.card:ℝ)^16

lemma adjEnergy_mul (A : Finset G) (B : Finset H) :
    adjEnergy (A ×ˢ B) = adjEnergy A * adjEnergy B := by
  unfold adjEnergy
  simp only [adjWord_mul,mul_pow]
  have h (s : G × H) :
      (∑ x : G×H, adjWord A s.1 x.1 ^ 2 * adjWord B s.2 x.2 ^ 2) =
        (∑ x, adjWord A s.1 x ^ 2) * (∑ x, adjWord B s.2 x ^ 2) :=
    sum_sep (fun x => adjWord A s.1 x ^ 2) (fun x => adjWord B s.2 x ^ 2)
  simp only [h]
  exact sum_sep (fun s => ∑ x, adjWord A s x ^ 2) (fun s => ∑ x, adjWord B s x ^ 2)

theorem adjRatio_mul (A : Finset G) (B : Finset H) :
    adjRatio (A ×ˢ B) = adjRatio A * adjRatio B := by
  unfold adjRatio
  simp only [Fintype.card_prod, card_product, Nat.cast_mul,adjEnergy_mul,mul_pow,
    div_eq_mul_inv,mul_inv_rev]
  ring

theorem adjacentGreen (A : Finset G) (ha : 1 ≤ adjRatio A) :
    A.card^15 ≤ Fintype.card G^5 * G12.cyclicCount A := by
  by_cases e : A.card=0
  · simp [e]
  have p : 0 < (A.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
  unfold adjRatio at ha
  rw [le_div_iff₀ (pow_pos p _),one_mul] at ha
  have h := mul_le_mul_of_nonneg_left (adjacent_strong_count A)
    (show 0 ≤ (A.card:ℝ)*(Fintype.card G:ℝ)^5 by positivity)
  have k : (Fintype.card G:ℝ)^6 * adjEnergy A ≤
      (A.card:ℝ)*((Fintype.card G:ℝ)^5 * G12.cyclicCount A) := by
    convert h using 1
    · unfold adjEnergy
      field_simp
    · ring
  have H : (A.card:ℝ)^15 ≤ (Fintype.card G:ℝ)^5 * G12.cyclicCount A := by
    apply le_of_mul_le_mul_left _ p
    convert ha.trans k using 1
    ring
  exact_mod_cast H

#print axioms adjRatio_mul
#print axioms adjacentGreen
end G12.RootAdjacent

