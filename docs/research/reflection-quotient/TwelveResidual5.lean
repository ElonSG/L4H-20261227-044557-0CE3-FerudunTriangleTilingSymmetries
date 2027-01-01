import ReflectionForcedCorner

namespace FerudunReflection

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem pivot_mem {s : Piece} {x : Cell}
    (cell : ferudunCell 12 x) (hle : x 0 ≤ x 1) (hnew : x ∉ s) :
    x ∈ halfBoard 12 \ s :=
  Finset.mem_sdiff.mpr ⟨halfBoard_mem.mpr ⟨cell, hle⟩, hnew⟩

theorem checked5 :
    checkCovered 12 (orbitBlock shape5) 1 shape5 (.node ![1,7,28] []) = true := by
  apply checkCovered_leaf
  · apply pivot_mem
    · refine ⟨by decide +kernel, 1, ?_, ?_⟩
      · exact Or.inl (rfl : (1 : ℤ) = 1)
      · intro i
        fin_cases i <;> decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel


end FerudunReflection
