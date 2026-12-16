import G12.RootMomentLift
set_option linter.unusedSectionVars false
noncomputable section
namespace G12.RootMoment
open G12.GraphReduction Finset
open scoped Classical
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

lemma overlap_mul (A : Finset G) (B : Finset H) (s : G × H) :
    overlap (A ×ˢ B) s = overlap A s.1 ×ˢ overlap B s.2 := by
  ext p
  simp only [overlap, mem_filter, mem_product, Prod.fst_add, Prod.snd_add]
  tauto

lemma row_mul (A : Finset G) (B : Finset H) (s : G × H) :
    rowNum (A ×ˢ B) s = rowNum A s.1 * rowNum B s.2 := by
  simp only [rowNum,overlap_mul, card_product, Nat.cast_mul]

def triple (A : Finset G) (s v : G) : Finset G :=
  (overlap A s).filter fun x => x+v ∈ A

lemma col_card (A : Finset G) (s v : G) : colNum A s v = (triple A s v).card := by
  let E : {x : ↥(overlap A s) // (x:G)+v ∈ A} ≃ ↥(triple A s v) :=
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨x.val.property,x.property⟩⟩
      invFun := fun y => ⟨⟨y.val,(mem_filter.mp y.property).1⟩,(mem_filter.mp y.property).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  unfold colNum
  rw [Nat.card_congr E, Nat.card_eq_fintype_card,Fintype.card_coe]

lemma triple_mul (A : Finset G) (B : Finset H) (s v : G × H) :
    triple (A ×ˢ B) s v = triple A s.1 v.1 ×ˢ triple B s.2 v.2 := by
  ext p
  simp only [triple, overlap_mul, mem_filter, mem_product, Prod.fst_add, Prod.snd_add]
  tauto

lemma col_mul (A : Finset G) (B : Finset H) (s v : G × H) :
    colNum (A ×ˢ B) s v = colNum A s.1 v.1 * colNum B s.2 v.2 := by
  simp only [col_card,triple_mul,card_product,Nat.cast_mul]

lemma sum_sep (f : G → ℝ) (h : H → ℝ) :
    (∑ p : G × H, f p.1 * h p.2) = (∑ x,f x)*(∑ y,h y) := by
  simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

lemma moment_mul (A : Finset G) (B : Finset H) (s : G × H) :
    cubeMoment (A ×ˢ B) s = cubeMoment A s.1 * cubeMoment B s.2 := by
  unfold cubeMoment
  simp only [col_mul,mul_pow]
  exact sum_sep (fun v => colNum A s.1 v ^ 3) (fun v => colNum B s.2 v ^ 3)

def rSum (A : Finset G) : ℝ := ∑ s, (cubeMoment A s)^3/(rowNum A s)^4
def eSum (A : Finset G) : ℝ := ∑ s, (rowNum A s)^3

lemma rSum_mul (A : Finset G) (B : Finset H) : rSum (A ×ˢ B) = rSum A * rSum B := by
  unfold rSum
  simp only [moment_mul,row_mul,mul_pow,mul_div_mul_comm]
  exact sum_sep (fun s => cubeMoment A s ^ 3 / rowNum A s ^ 4) (fun s => cubeMoment B s ^ 3 / rowNum B s ^ 4)

lemma eSum_mul (A : Finset G) (B : Finset H) : eSum (A ×ˢ B) = eSum A * eSum B := by
  unfold eSum
  simp only [row_mul,mul_pow]
  exact sum_sep (fun s => rowNum A s ^ 3) (fun s => rowNum B s ^ 3)

def newRatio (A : Finset G) : ℝ := (Fintype.card G:ℝ)^6 * rSum A / (A.card:ℝ)^15
def oldRatio (A : Finset G) : ℝ := (Fintype.card G:ℝ)^6 * eSum A^4 / (A.card:ℝ)^22

theorem newRatio_mul (A : Finset G) (B : Finset H) :
    newRatio (A ×ˢ B) = newRatio A * newRatio B := by
  unfold newRatio
  simp only [Fintype.card_prod, card_product, Nat.cast_mul, rSum_mul, mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring
theorem oldRatio_mul (A : Finset G) (B : Finset H) :
    oldRatio (A ×ˢ B) = oldRatio A * oldRatio B := by
  unfold oldRatio
  simp only [Fintype.card_prod, card_product, Nat.cast_mul, eSum_mul, mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem rootMomentGreen (A : Finset G) (h : 1 ≤ newRatio A) :
    A.card^15 ≤ Fintype.card G^5 * G12.cyclicCount A := by
  by_cases he : A.card=0
  · simp [he]
  have hp : 0 < (A.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
  unfold newRatio at h
  rw [le_div_iff₀ (pow_pos hp _),one_mul] at h
  have t := mul_le_mul_of_nonneg_left (root_moment_count A)
    (show 0 ≤ (Fintype.card G:ℝ)^5 by positivity)
  have t' : (Fintype.card G : ℝ)^6 * rSum A ≤
      (Fintype.card G : ℝ)^5 * G12.cyclicCount A := by
    convert t using 1; unfold rSum; ring
  exact_mod_cast h.trans t'

#print axioms newRatio_mul
#print axioms oldRatio_mul
#print axioms rootMomentGreen
end G12.RootMoment

