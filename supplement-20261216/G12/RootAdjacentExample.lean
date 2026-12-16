import G12.RootAdjacentTensor
import G12.RootMomentExample

set_option linter.unusedSectionVars false
noncomputable section
namespace G12.RootAdjacent
open Finset G12.RootMoment G12.GraphReduction
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fourN (A : Finset G) (s y v : G) : ℕ :=
  (((A.filter fun x => x+s∈A).filter fun x => x+y∈A).filter fun x => x+v∈A).card

def wN (A : Finset G) (x y : G) : ℕ := if x+y∈A then 1 else 0

def wordN (A : Finset G) (s x : G) : ℕ :=
  if twoN A s = 0 then 0 else
  ∑ y, ∑ v, threeN A s y * fourN A s y v * wN A x y * wN A x v

def adjRat (A : Finset G) : ℚ :=
  (Fintype.card G:ℚ)^6 * (∑ s, ∑ x, (wordN A s x:ℚ)^2) / (A.card:ℚ)^16

lemma fourN_eq (A : Finset G) (s y v : G) : (fourN A s y v:ℝ) = colPair A s y v := by
  rw [colPair_card]
  congr 1
  exact congrArg card (ext fun x => by simp only [four, triple, overlap, mem_filter])

lemma wN_eq (A : Finset G) (x y : G) : (wN A x y:ℝ) = Wbit A x y := by
  unfold wN Wbit
  split <;> simp

lemma wordN_eq (A : Finset G) (s x : G) : (wordN A s x:ℝ) = adjWord A s x := by
  unfold wordN adjWord
  by_cases h : twoN A s = 0
  · have h' : rowNum A s = 0 := by rw [←twoN_eq,h]; simp
    simp [h,h']
  · have h' : rowNum A s ≠ 0 := by rw [←twoN_eq]; exact_mod_cast h
    simp only [h,h',if_false,Nat.cast_sum,Nat.cast_mul,threeN_eq,fourN_eq,wN_eq]

lemma adjRat_eq (A : Finset G) : (adjRat A:ℝ) = adjRatio A := by
  unfold adjRat adjRatio adjEnergy
  push_cast
  simp only [wordN_eq]

def d16 : Finset (ZMod 16) := {1,2,3,5,8,9,14}
def d17 : Finset (ZMod 17) := {2,4,7,11,13,14,15,16}
def d18 : Finset (ZMod 18) := {0,3,4,5,6,9,11,12,15}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma adj16 : adjRat d16 = 38140467216384 / 33232930569601 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma adj17 : adjRat d17 = 125723641882901 / 140737488355328 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma adj18 : adjRat d18 = 7789329088 / 3486784401 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma non16 : newRat d16 = 9597973860188160 / 11398895185373143 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma non17 : newRat d17 = 1062260643230969 / 1688849860263936 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma non18 : newRat d18 = 463899522331424 / 226037772363627 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma old16 : oldRat d16 = 3825005689072254976 / 3909821048582988049 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma old17 : oldRat d17 = 13932219912780625 / 18014398509481984 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma old18 : oldRat d18 = 32629228840000 / 22876792454961 := by decide +kernel

abbrev AdjHost := ((ZMod 16 × ZMod 16) × ((ZMod 17 × ZMod 17) × (ZMod 17 × ZMod 17))) ×
    ((ZMod 18 × ZMod 18) × ZMod 18)

def adjSet : Finset AdjHost :=
  ((d16 ×ˢ d16) ×ˢ ((d17 ×ˢ d17) ×ˢ (d17 ×ˢ d17))) ×ˢ ((d18 ×ˢ d18) ×ˢ d18)

theorem adjSeparation :
    oldRatio adjSet < 1 ∧ newRatio adjSet < 1 ∧ 1 < adjRatio adjSet := by
  unfold adjSet
  simp only [oldRatio_mul,newRatio_mul,adjRatio_mul]
  simp only [←oldRat_eq,←newRat_eq,←adjRat_eq,adj16,adj17,adj18,non16,non17,non18,
    old16,old17,old18,Rat.cast_div]
  norm_num

theorem verified_adjacent :
    (adjSet.card:ℝ)/(Fintype.card AdjHost) = 98/83521 ∧
    oldRatio adjSet < 1 ∧ newRatio adjSet < 1 ∧
    adjSet.card^15 ≤ Fintype.card AdjHost^5 * G12.cyclicCount adjSet := by
  have h16 : d16.card = 7 := by decide +kernel
  have h17 : d17.card = 8 := by decide +kernel
  have h18 : d18.card = 9 := by decide +kernel
  refine ⟨?_,adjSeparation.1,adjSeparation.2.1,adjacentGreen _ adjSeparation.2.2.le⟩
  simp only [adjSet,card_product,h16,h17,h18,Fintype.card_prod,ZMod.card]
  norm_num

#print axioms adjSeparation
#print axioms verified_adjacent
end G12.RootAdjacent
