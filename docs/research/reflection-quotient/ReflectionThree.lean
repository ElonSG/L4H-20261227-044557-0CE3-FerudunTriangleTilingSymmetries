import ReflectionSearch

namespace FerudunReflection

set_option maxRecDepth 20000 in
set_option maxHeartbeats 500000 in
theorem side_three_search : possibleReflection 3 = false := by
  decide +kernel

theorem side_three_canonical_reflection {u : Finset Piece} (hu : ferudunTiling 3 u) :
    ferudunAct (Equiv.swap 0 1) u ≠ u :=
  no_swap_fixed_of_search (by decide) side_three_search hu

end FerudunReflection

#print axioms FerudunReflection.side_three_canonical_reflection
