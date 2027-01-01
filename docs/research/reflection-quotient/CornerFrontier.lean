import ReflectionNeighbor
import CertificateTwelve

namespace FerudunReflection

def frontier : Finset Piece :=
  {shape1, shape2, shape3, shape4, shape5, shape6}

def packedCornerStates : Finset Piece :=
  (frontier.biUnion fun s => s.powerset).filter fun s => corner 12 ∈ s

def verifiedCornerStates (n : ℕ) (states terminal : Finset Piece) : Bool :=
  decide ({corner n} ∈ states ∧
    ∀ s ∈ states, (shapeWeight s = n → s ∈ terminal) ∧ expandLocal n s ⊆ states)

theorem closure_complete {n : ℕ} {states terminal : Finset Piece} (h : verifiedCornerStates n states terminal = true)
    (k : ℕ) : candidatesLocal n k ⊆ states := by
  unfold verifiedCornerStates at h
  have h' := of_decide_eq_true h
  induction k with
  | zero =>
    intro s hs
    rw [candidatesLocal, Finset.mem_singleton] at hs
    exact hs ▸ h'.1
  | succ k ih =>
    intro s hs
    obtain ⟨p, hp, hps⟩ := Finset.mem_biUnion.mp hs
    exact (h'.2 p (ih hp)).2 hps

theorem frontier_complete {n : ℕ} {states terminal : Finset Piece} (hn : 0 < n)
    (h : verifiedCornerStates n states terminal = true) :
    invariantCornerCandidates n ⊆ terminal := by
  intro s hs
  have ht := (invariantCorner_le_local hn) hs
  unfold invariantCornerLocal at ht
  obtain ⟨hreach, hw⟩ := Finset.mem_filter.mp ht
  have hmem := closure_complete h (n - 1) hreach
  unfold verifiedCornerStates at h
  exact ((of_decide_eq_true h).2 s hmem).1 hw

end FerudunReflection

#print axioms FerudunReflection.frontier_complete
