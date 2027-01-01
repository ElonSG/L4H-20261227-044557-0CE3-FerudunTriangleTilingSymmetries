import CornerFrontierData

namespace FerudunReflection

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem twelve_corner_closed : verifiedCornerStates 12 twelveStates frontier = true := by
  unfold verifiedCornerStates
  apply decide_eq_true
  constructor
  · decide +kernel
  · intro s hs
    simp only [twelveStates, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end FerudunReflection

#print axioms FerudunReflection.twelve_corner_closed
