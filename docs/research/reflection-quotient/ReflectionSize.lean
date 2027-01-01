import ReflectionFinite

namespace FerudunReflection

theorem cellWeight_pos (x : Cell) : 0 < cellWeight x := by
  unfold cellWeight
  split <;> decide

theorem card_le_weight (s : Piece) : s.card ≤ shapeWeight s := by
  unfold shapeWeight
  calc
    s.card = ∑ _x ∈ s, 1 := by simp
    _ ≤ ∑ x ∈ s, cellWeight x :=
      Finset.sum_le_sum fun x _ => cellWeight_pos x

theorem halfRep_le (x : Cell) : halfRep x 0 ≤ halfRep x 1 := by
  unfold halfRep
  split
  · assumption
  · simp
    omega

theorem halfRep_mem_halfBoard {n : ℕ} {x : Cell} (hx : ferudunCell n x) :
    halfRep x ∈ halfBoard n := by
  rw [halfBoard_mem]
  refine ⟨?_, halfRep_le x⟩
  unfold halfRep
  split
  · exact hx
  · obtain ⟨hsum, r, hr, h⟩ := hx
    refine ⟨?_, r, hr, ?_⟩
    · simp only [mirrorCell_zero, mirrorCell_one, mirrorCell_two]
      omega
    · intro i
      exact h (Equiv.swap 0 1 i)

theorem card_eq_weight_reps {s : Piece}
    (fixed : mirrorPiece s = s) :
    s.card = shapeWeight (s.image halfRep) := by
  classical
  have fiber_card (v : Cell) (hv : v ∈ s.image halfRep) :
      (s.filter (fun x => halfRep x = v)).card = cellWeight v := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hv : halfRep x ∈ s := by
      by_cases h : x 0 ≤ x 1
      · simpa [halfRep, h] using hx
      · have : mirrorCell x ∈ s := by
          rw [← fixed]
          exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        simpa [halfRep, h] using this
    have hvm : mirrorCell (halfRep x) ∈ s := by
      rw [← fixed]
      exact Finset.mem_image.mpr ⟨halfRep x, hv, rfl⟩
    have eqset : s.filter (fun y => halfRep y = halfRep x) =
        {halfRep x, mirrorCell (halfRep x)} := by
      ext y
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      have hre : halfRep (halfRep x) = halfRep x := by
        unfold halfRep
        by_cases h : x 0 ≤ x 1
        · simp [h]
        · simp [h]
          omega
      have hkey : halfRep y = halfRep x ↔ y = halfRep x ∨ y = mirrorCell (halfRep x) := by
        simpa only [hre] using (halfRep_eq_iff (x := y) (y := halfRep x))
      rw [hkey]
      constructor
      · exact And.right
      · intro h
        rcases h with he | he
        · exact ⟨he ▸ hv, Or.inl he⟩
        · exact ⟨he ▸ hvm, Or.inr he⟩
    rw [eqset, cellWeight]
    split
    · rename_i h
      rw [(mirrorCell_eq_self_iff (halfRep x)).mpr h]
      simp
    · rename_i h
      have hne : halfRep x ≠ mirrorCell (halfRep x) := by
        intro he
        exact h ((mirrorCell_eq_self_iff _).mp he.symm)
      exact Finset.card_pair hne
  unfold shapeWeight
  calc
    s.card = ∑ v ∈ s.image halfRep, (s.filter (fun x => halfRep x = v)).card :=
      Finset.card_eq_sum_card_image halfRep s
    _ = _ := Finset.sum_congr rfl fiber_card

def invariantCornerCandidates (n : ℕ) : Finset Piece :=
  (candidates (halfBoard n) n {corner n} (n - 1)).filter fun s => shapeWeight s = n

theorem invariant_corner_enumerated {n : ℕ} {u : Finset Piece}
    (hn : 0 < n) (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u) :
    ∃ s ∈ u, s.image halfRep ∈ invariantCornerCandidates n := by
  obtain ⟨s, hs, hcorner, hfixed⟩ := invariant_corner hn hu hf
  have hweight : shapeWeight (s.image halfRep) = n :=
    (card_eq_weight_reps hfixed).symm.trans (hu.2.1 s hs).1
  have hboard (x : Cell) (hx : x ∈ s) : ferudunCell n x :=
    (hu.2.2.2.1 x).mpr ⟨s, hs, hx⟩
  refine ⟨s, hs, Finset.mem_filter.mpr ⟨?_, hweight⟩⟩
  apply candidates_complete
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact halfRep_mem_halfBoard (hboard y hy)
  · exact halfRep_image_connected (hu.2.1 s hs).2 hboard
  · exact hweight.le
  · simp only [Finset.singleton_subset_iff]
    exact Finset.mem_image.mpr ⟨corner n, hcorner, rfl⟩
  · exact ⟨corner n, Finset.mem_singleton_self _⟩
  · have hc := card_le_weight (s.image halfRep)
    rw [hweight] at hc
    simpa using Nat.le_trans hc (by omega : n ≤ 1 + (n - 1))

end FerudunReflection

#print axioms FerudunReflection.card_eq_weight_reps
#print axioms FerudunReflection.invariant_corner_enumerated
