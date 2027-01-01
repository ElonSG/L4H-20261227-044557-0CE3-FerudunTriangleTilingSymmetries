import ReflectionForcedCorner

namespace FerudunReflection

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem pivot_mem {s : Piece} {x : Cell}
    (cell : ferudunCell 12 x) (hle : x 0 ≤ x 1) (hnew : x ∉ s) :
    x ∈ halfBoard 12 \ s :=
  Finset.mem_sdiff.mpr ⟨halfBoard_mem.mpr ⟨cell, hle⟩, hnew⟩

def secondBlock : Piece :=
  {![2,11,23], ![4,10,22], ![5,11,20], ![7,10,19], ![8,11,17], ![10,10,16], ![11,11,14]}

theorem checked3leaf :
    checkCovered 12 (orbitBlock shape3) 1 (shape3 ∪ secondBlock) (.node ![4,4,28] []) = true := by
  apply checkCovered_leaf
  · apply pivot_mem
    · refine ⟨by decide +kernel, 1, ?_, ?_⟩
      · exact Or.inl (rfl : (1 : ℤ) = 1)
      · intro i
        fin_cases i <;> decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem checked3 :
    checkCovered 12 (orbitBlock shape3) 2 shape3
      (.node ![2,11,23] [(secondBlock, .node ![4,4,28] [])]) = true := by
  apply checkCovered_single
  · apply pivot_mem
    · refine ⟨by decide +kernel, 2, ?_, ?_⟩
      · exact Or.inr (rfl : (2 : ℤ) = 2)
      · intro i
        fin_cases i <;> decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · exact checked3leaf


end FerudunReflection
