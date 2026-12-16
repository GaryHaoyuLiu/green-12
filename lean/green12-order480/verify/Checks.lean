import Green
open Green

theorem empty_rejected : accepted 4 [] = false := by decide +kernel
theorem malformed_rejected : accepted 3 [0,1,1] = false := by decide +kernel
theorem noncanonical_rejected : accepted 2 [1,2] = false := by decide +kernel
theorem trivial_rejected : accepted 1 [0] = false := by decide +kernel

theorem c2_one : literalL 2 [0] = 2 := by
  rw [cyclic_equiv]
  decide +kernel

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem c2_full : literalL 2 [0,1] = 1024 := by
  rw [cyclic_equiv]
  decide +kernel

theorem c3_pair : literalL 3 [0,1] = 306 := by
  rw [cyclic_equiv]
  decide +kernel

theorem c3_not_counterexample : accepted 3 [0,1] = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq, accepted_iff, c3_pair]
  decide +kernel

#print axioms c2_full
#print axioms c3_pair
#print axioms c3_not_counterexample
