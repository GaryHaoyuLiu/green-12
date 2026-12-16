import Mathlib.Tactic.NormNum

/-! Exact gauge and arithmetic certificates for the ten-element binary host.
    Labels 0..15 are the bit model of F₂⁴. The geometric/matrix identifications
    and its edge transitivity are explained separately in memory_gap_small.md. -/
namespace G12.MemoryGapSmall

def A : List Nat := [3,5,6,7,9,10,11,12,13,14]
def I : List Nat := List.range 16
def Filt (a : Nat) (i : Nat) : Bool := A.contains (Nat.xor a i)
def qi (a b : Nat) : Nat :=
  (A.filter fun i => Filt a i && Filt b i).length
def mi (a : Nat) : Nat := qi 0 a


def parity (x : Nat) : Bool := [1,2,4,7,8,11,13,14].contains x
def polar (a b : Nat) : Bool := Bool.xor (parity a && parity b) (parity (Nat.land a b))

def q (a b : Nat) : Int :=
  if a = 0 ∧ b = 0 then 10
  else if a = 0 ∨ b = 0 ∨ a = b then 6
  else if polar a b then 3 else 4

def r (a b : Nat) : Int :=
  if a = 0 ∨ b = 0 then 0 else if a = b then 24
  else if polar a b then -6 else 4

set_option maxHeartbeats 0 in
theorem exact_local_kernels : ∀ (a b : Fin 16),
    q a b = qi a b ∧ r a b = (10:Int)*qi a b - (mi a:Int)*mi b := by decide +kernel

theorem degree_data : I.map mi = 10 :: List.replicate 15 6 := by decide +kernel

def fourthPart (M : Nat → Nat → Int) (a b : Nat) : Int :=
  I.foldl (fun s c => s + M a c * M a (Nat.xor a b) * M (Nat.xor a b) (Nat.xor b c) *
      M (Nat.xor b c) c) 0

def fifthPart (M : Nat → Nat → Int) (a b : Nat) : Int :=
  I.foldl (fun s c =>
      I.foldl (fun s e =>
        s + M a e * M a (Nat.xor a b) * M (Nat.xor a b) (Nat.xor b c) *
          M (Nat.xor b c) (Nat.xor c e) * M (Nat.xor c e) e) s) 0

def orbits : List (Nat × Nat × Nat) := [(0, 0, 1),(0, 3, 10),(0, 15, 5),(3, 0, 10),(3, 12, 30),(3, 5, 60),(3, 13, 20),(3, 3, 10),(3, 15, 30),(15, 0, 5),(15, 1, 20),(15, 3, 30),(15, 7, 20),(15, 15, 5)]

def cyc4 (M : Nat → Nat → Int) : Int :=
  (orbits.map fun (a,b,w) => (w:Int)*fourthPart M a b).sum
def cyc5 (M : Nat → Nat → Int) : Int :=
  (orbits.map fun (a,b,w) => (w:Int)*fifthPart M a b).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_0 : fourthPart q 0 0 = 42400 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_1 : fourthPart q 0 3 = 9504 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_2 : fourthPart q 0 15 = 9504 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_3 : fourthPart q 3 0 = 9504 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_4 : fourthPart q 3 12 = 3712 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_5 : fourthPart q 3 5 = 2592 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_6 : fourthPart q 3 13 = 2592 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_7 : fourthPart q 3 3 = 9504 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_8 : fourthPart q 3 15 = 3712 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_9 : fourthPart q 15 0 = 9504 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_10 : fourthPart q 15 1 = 2592 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_11 : fourthPart q 15 3 = 3712 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_12 : fourthPart q 15 7 = 2592 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fourth_13 : fourthPart q 15 15 = 9504 := by decide +kernel

theorem fourth_count : cyc4 q = 1115200 := by
  simp only [cyc4,orbits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fourth_0,fourth_1,fourth_2,fourth_3,fourth_4,fourth_5,fourth_6,fourth_7,fourth_8,fourth_9,fourth_10,fourth_11,fourth_12,fourth_13]
  norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_0 : fifthPart q 0 0 = 1849600 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_1 : fifthPart q 0 3 = 601344 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_2 : fifthPart q 0 15 = 601344 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_3 : fifthPart q 3 0 = 401472 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_4 : fifthPart q 3 12 = 236864 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_5 : fifthPart q 3 5 = 173592 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_6 : fifthPart q 3 13 = 173592 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_7 : fifthPart q 3 3 = 601344 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_8 : fifthPart q 3 15 = 236864 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_9 : fifthPart q 15 0 = 401472 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_10 : fifthPart q 15 1 = 173592 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_11 : fifthPart q 15 3 = 236864 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_12 : fifthPart q 15 7 = 173592 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma fifth_13 : fifthPart q 15 15 = 601344 := by decide +kernel

theorem fifth_count : cyc5 q = 68060800 := by
  simp only [cyc5,orbits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fifth_0,fifth_1,fifth_2,fifth_3,fifth_4,fifth_5,fifth_6,fifth_7,fifth_8,fifth_9,fifth_10,fifth_11,fifth_12,fifth_13]
  norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_0 : fifthPart r 0 0 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_1 : fifthPart r 0 3 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_2 : fifthPart r 0 15 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_3 : fifthPart r 3 0 = -1290240 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_4 : fifthPart r 3 12 = -19456 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_5 : fifthPart r 3 5 = -135936 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_6 : fifthPart r 3 13 = -135936 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_7 : fifthPart r 3 3 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_8 : fifthPart r 3 15 = -19456 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_9 : fifthPart r 15 0 = -1290240 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_10 : fifthPart r 15 1 = -135936 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_11 : fifthPart r 15 3 = -19456 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_12 : fifthPart r 15 7 = -135936 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private lemma negative_residual_13 : fifthPart r 15 15 = 0 := by decide +kernel

theorem negative_residual : cyc5 r = -37416960 := by
  simp only [cyc5,orbits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,negative_residual_0,negative_residual_1,negative_residual_2,negative_residual_3,negative_residual_4,negative_residual_5,negative_residual_6,negative_residual_7,negative_residual_8,negative_residual_9,negative_residual_10,negative_residual_11,negative_residual_12,negative_residual_13]
  norm_num

def hword (s x : Nat) : Int :=
  (A.filter (Filt s)).foldl (fun b u => b + (mi (Nat.xor x u):Int) *
    (I.foldl (fun c y => if Filt x y && Filt u y then c + q s y else c) 0)) 0

def adjPart (s : Nat) : Int := I.foldl (fun b x => b+(hword s x)^2) 0
def farPart (s : Nat) : Int := I.foldl (fun b y => b+(q s y)^3) 0

theorem far_parts : farPart 0 = 4240 ∧ farPart 3 = 1032 ∧ farPart 15 = 1032 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adj_part_zero : adjPart 0 = 106393600 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adj_part_two : adjPart 3 = 15264384 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adj_part_four : adjPart 15 = 15264384 := by decide +kernel

theorem adj_parts_sum : adjPart 0 + 10 * adjPart 3 + 5 * adjPart 15 = 335359360 := by
  rw [adj_part_zero,adj_part_two,adj_part_four]
  norm_num

#print axioms exact_local_kernels
#print axioms far_parts
#print axioms adj_parts_sum

def d : ℚ := 128/125
def t4 : ℚ := 11419648/9765625
def t5 : ℚ := 1393885184/1220703125
def a4 : ℚ := 2003/2000
def a5 : ℚ := 20003/20000

theorem ratio_crossings :
    (52079673344/152587890625:ℚ) < 1 ∧
    (17170399232/30517578125:ℚ) < 1 ∧
    (d^5*a5)^33-(5/32:ℚ)*((d*t4)^33-(d^5*a4)^33) < -1 ∧ 79 < t5^33 := by
  unfold d a5 t4 a4 t5
  norm_num

theorem signed_mat_gain : t5 - d^5*a5 = 301398294528/19073486328125 := by
  unfold d a5 t5
  norm_num

#print axioms degree_data
#print axioms fourth_count
#print axioms fifth_count
#print axioms negative_residual
#print axioms ratio_crossings
#print axioms signed_mat_gain
end G12.MemoryGapSmall
