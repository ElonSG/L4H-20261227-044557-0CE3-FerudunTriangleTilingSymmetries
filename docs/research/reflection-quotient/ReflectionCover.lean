import ReflectionQuotient

namespace FerudunReflection

theorem halfRep_mirror (x : Fin 3 → ℤ) : halfRep (mirrorCell x) = halfRep x := by
  rcases lt_trichotomy (x 0) (x 1) with h | h | h
  · have hn : ¬ mirrorCell x 0 ≤ mirrorCell x 1 := by simpa using h
    simp only [halfRep, ite_eq_left h.le, ite_eq_right hn, mirrorCell_involutive x]
  · rw [(mirrorCell_eq_self_iff x).mpr h]
  · have hp : mirrorCell x 0 ≤ mirrorCell x 1 := by simpa using h.le
    simp only [halfRep, ite_eq_left hp, ite_eq_right (not_le.mpr h)]

theorem halfRep_eq_iff {x y : Fin 3 → ℤ} :
    halfRep x = halfRep y ↔ (x = y ∨ x = mirrorCell y) := by
  constructor
  · unfold halfRep
    split <;> split
    · exact Or.inl
    · exact Or.inr
    · intro h
      right
      simpa [mirrorCell_involutive x] using congrArg mirrorCell h
    · intro h
      exact Or.inl (mirrorCell_involutive.injective h)
  · rintro (rfl | rfl)
    · rfl
    · exact halfRep_mirror y

theorem halfRep_mem_image_iff {s : Finset (Fin 3 → ℤ)}
    (hs : mirrorPiece s = s) (x : Fin 3 → ℤ) :
    halfRep x ∈ s.image halfRep ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
    rcases (halfRep_eq_iff.mp heq.symm) with hxy | hxy
    · exact hxy ▸ hy
    · rw [hxy, ← hs]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem halfRep_image_disjoint_iff {s t : Finset (Fin 3 → ℤ)}
    (hs : mirrorPiece s = s) (ht : mirrorPiece t = t) :
    Disjoint (s.image halfRep) (t.image halfRep) ↔ Disjoint s t := by
  constructor
  · intro h
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxt
    exact Finset.disjoint_left.mp h ((halfRep_mem_image_iff hs x).mpr hx)
      ((halfRep_mem_image_iff ht x).mpr hxt)
  · intro h
    refine Finset.disjoint_left.mpr ?_
    intro v hv hvt
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.disjoint_left.mp h hx ((halfRep_mem_image_iff ht x).mp hvt)

theorem quotient_covers_iff {n : ℕ} {blocks : Finset (Finset (Fin 3 → ℤ))}
    (hfixed : ∀ s ∈ blocks, mirrorPiece s = s)
    (hinside : ∀ s ∈ blocks, ∀ x ∈ s, ferudunCell n x) :
    (∀ x, ferudunCell n x ↔ ∃ s ∈ blocks, x ∈ s) ↔
    (∀ x, ferudunCell n x → ∃ s ∈ blocks, halfRep x ∈ s.image halfRep) := by
  constructor
  · intro h x hboard
    obtain ⟨s, hs, hx⟩ := (h x).mp hboard
    exact ⟨s, hs, (halfRep_mem_image_iff (hfixed s hs) x).mpr hx⟩
  · intro h x
    constructor
    · intro hboard
      obtain ⟨s, hs, hx⟩ := h x hboard
      exact ⟨s, hs, (halfRep_mem_image_iff (hfixed s hs) x).mp hx⟩
    · rintro ⟨s, hs, hx⟩
      exact hinside s hs x hx

end FerudunReflection

#print axioms FerudunReflection.halfRep_eq_iff
#print axioms FerudunReflection.halfRep_image_disjoint_iff
#print axioms FerudunReflection.quotient_covers_iff
