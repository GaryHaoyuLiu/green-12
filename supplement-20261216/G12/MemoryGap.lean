import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace G12.MemoryGap

def d : ℚ := 6208/6125
def t4 : ℚ := 21026915414441984/19309831474609375
def t5 : ℚ := 4444839304101627953152/4139545122369384765625
def a4 : ℚ := 1302181776639808/1301922672546125
def a5 : ℚ := 216583454501796669632/216581346191410624375
def s : ℚ := 17/679

theorem rate_gap : d*t4 > d^5*a4 ∧ d^5*a4 ≥ d^5*a5 := by
  unfold d t4 a4 a5
  norm_num

theorem signed_gain : 1 < d^5*a5 ∧ d^5*a5 < t5 := by
  unfold d a5 t5
  norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem exact_gap :
    (d^5*a5)^91-(5/2:ℚ)*s*((d*t4)^91-(d^5*a4)^91) < -9 ∧ 648 < t5^91 := by
  unfold d a5 s t4 a4 t5
  norm_num

#print axioms rate_gap
#print axioms signed_gain
#print axioms exact_gap
end G12.MemoryGap
