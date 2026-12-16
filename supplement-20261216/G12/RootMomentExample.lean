import G12.RootMomentTensor
import Mathlib.Data.ZMod.Basic
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace G12.RootMoment
open Finset
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def twoN (A : Finset G) (s : G) : ℕ := (A.filter fun x => x+s ∈ A).card
def threeN (A : Finset G) (s v : G) : ℕ := ((A.filter fun x => x+s∈A).filter fun x => x+v∈A).card
def cMomentN (A : Finset G) (s : G) : ℕ := ∑ v, (threeN A s v)^3
def newRat (A : Finset G) : ℚ :=
  (Fintype.card G:ℚ)^6 * (∑ s, (cMomentN A s:ℚ)^3 / (twoN A s:ℚ)^4) / (A.card:ℚ)^15
def oldRat (A : Finset G) : ℚ :=
  (Fintype.card G:ℚ)^6 * (∑ s, (twoN A s:ℚ)^3)^4 / (A.card:ℚ)^22

lemma twoN_eq (A : Finset G) (s : G) : (twoN A s:ℝ) = rowNum A s := by
  unfold rowNum twoN overlap
  congr 1
  exact congrArg card (ext fun x => by simp only [mem_filter])

lemma threeN_eq (A : Finset G) (s v : G) : (threeN A s v:ℝ) = colNum A s v := by
  rw [col_card]
  unfold triple overlap threeN
  congr 1
  exact congrArg card (ext fun x => by simp only [mem_filter])

lemma momentN_eq (A : Finset G) (s : G) : (cMomentN A s:ℝ) = cubeMoment A s := by
  simp only [cMomentN,cubeMoment,Nat.cast_sum,Nat.cast_pow,threeN_eq]

lemma newRat_eq (A : Finset G) : (newRat A:ℝ) = newRatio A := by
  unfold newRat newRatio rSum
  push_cast
  simp only [momentN_eq,twoN_eq]

lemma oldRat_eq (A : Finset G) : (oldRat A:ℝ) = oldRatio A := by
  unfold oldRat oldRatio eSum
  push_cast
  simp only [twoN_eq]

def c12 : Finset (ZMod 12) := {0,1,2,3,4,6,8,10}
def b4 : Finset (ZMod 4) := {0,1,2}
abbrev Host := ((((ZMod 12 × ZMod 12) × ZMod 12) × ZMod 12) × ZMod 12) × ZMod 4
def exampleSet : Finset Host := ((((c12 ×ˢ c12) ×ˢ c12) ×ˢ c12) ×ˢ c12) ×ˢ b4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ratC : newRat c12 = 11689380047475531 / 10559709673160704 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ratB : newRat b4 = 33560576 / 43046721 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ratCo : oldRat c12 = 1126748524055625 / 1125899906842624 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma ratBo : oldRat b4 = 342102016 / 387420489 := by decide +kernel

theorem separation : oldRatio exampleSet < 1 ∧ 1 < newRatio exampleSet := by
  unfold exampleSet
  simp only [oldRatio_mul,newRatio_mul]
  simp only [←oldRat_eq,←newRat_eq,ratC,ratB,ratCo,ratBo,
    Rat.cast_div,Rat.cast_natCast]
  norm_num

theorem verified_example :
    (exampleSet.card:ℝ)/(Fintype.card Host) = 8/81 ∧
    oldRatio exampleSet < 1 ∧
    exampleSet.card^15 ≤ Fintype.card Host^5 * G12.cyclicCount exampleSet := by
  have hC : c12.card=8 := by decide +kernel
  have hB : b4.card=3 := by decide +kernel
  refine ⟨?_, separation.1, rootMomentGreen _ separation.2.le⟩
  simp only [exampleSet,card_product,hC,hB,Fintype.card_prod,ZMod.card]
  norm_num

#print axioms separation
#print axioms verified_example
end G12.RootMoment

