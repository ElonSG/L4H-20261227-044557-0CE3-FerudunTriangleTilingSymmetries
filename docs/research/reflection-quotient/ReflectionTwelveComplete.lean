import TwelveResidual1
import TwelveResidual2
import TwelveResidual3
import TwelveResidual4
import TwelveResidual5
import TwelveResidual6
import ReflectionClasses

namespace FerudunReflection

theorem side_twelve_canonical_reflection {u : Finset Piece} (hu : ferudunTiling 12 u) :
    ferudunAct (Equiv.swap 0 1) u ≠ u := by
  apply no_swap_fixed_of_forced_corner_certificates
    (states := twelveStates) (terminal := frontier) (by omega : 0 < 12)
    twelve_corner_closed ?_ hu
  intro s hs
  simp only [frontier, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, checked1⟩
  · exact ⟨_, _, checked2⟩
  · exact ⟨_, _, checked3⟩
  · exact ⟨_, _, checked4⟩
  · exact ⟨_, _, checked5⟩
  · exact ⟨_, _, checked6⟩

theorem side_twelve_no_reflection :
    ∀ σ : Equiv.Perm (Fin 3), (∃ i, σ i ≠ i) → (∀ i, σ (σ i) = i) →
      ∀ u, ferudunTiling 12 u → ferudunAct σ u ≠ u :=
  FerudunSymmetry.no_reflections_of_one (fun _ hu =>
    side_twelve_canonical_reflection hu)

end FerudunReflection

#print axioms FerudunReflection.side_twelve_no_reflection
