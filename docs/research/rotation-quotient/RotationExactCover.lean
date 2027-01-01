import RotationQuotient

namespace FerudunRotation

theorem turnPiece_mem {u : Tiling} (hf : ferudunAct turnPerm u = u)
    {s : Piece} (hs : s ∈ u) : turnPiece s ∈ u := by
  rw [← hf]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

theorem mem_pieceOrbit {s t : Piece} :
    t ∈ pieceOrbit s ↔ t = s ∨ t = turnPiece s ∨ t = turnPiece (turnPiece s) :=
  cycleOrbit_mem

theorem pieceOrbit_subset {u : Tiling} (hf : ferudunAct turnPerm u = u)
    {s : Piece} (hs : s ∈ u) : pieceOrbit s ⊆ u := by
  intro p hp
  rcases mem_pieceOrbit.mp hp with (rfl | rfl | rfl)
  · exact hs
  · exact turnPiece_mem hf hs
  · exact turnPiece_mem hf (turnPiece_mem hf hs)

theorem pieceOrbit_eq_of_shared_piece {s t p : Piece}
    (hsp : p ∈ pieceOrbit s) (htp : p ∈ pieceOrbit t) :
    pieceOrbit s = pieceOrbit t := by
  exact ((cycleOrbit_eq_iff turnPiece_thrice).mpr hsp).symm.trans
    ((cycleOrbit_eq_iff turnPiece_thrice).mpr htp)

theorem disjoint_turns_of_moved_piece {n : ℕ} {u : Tiling} (hu : ferudunTiling n u)
    (hf : ferudunAct turnPerm u = u) {s : Piece} (hs : s ∈ u)
    (hmoved : turnPiece s ≠ s) :
    Disjoint s (turnPiece s) ∧ Disjoint s (turnPiece (turnPiece s)) := by
  have htwice : turnPiece (turnPiece s) ≠ s := by
    intro he
    exact hmoved ((congrArg turnPiece he).symm.trans (turnPiece_thrice s))
  have hdis {t : Piece} (ht : t ∈ u) (hne : t ≠ s) : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact hne (hu.2.2.2.2 t ht s hs x hx' hx)
  exact ⟨hdis (turnPiece_mem hf hs) hmoved,
    hdis (turnPiece_mem hf (turnPiece_mem hf hs)) htwice⟩

def rotationOrbits (u : Tiling) : Finset Tiling := u.image pieceOrbit

def orbitSupport (o : Tiling) : Finset Piece := (o.biUnion id).image cellKey

theorem support_pieceOrbit (s : Piece) : orbitSupport (pieceOrbit s) = quotientBlock s := rfl

theorem covers_from_rotation {n : ℕ} {u : Tiling} (hu : ferudunTiling n u)
    (hf : ferudunAct turnPerm u = u) :
    ∀ x, ferudunCell n x ↔ ∃ o ∈ rotationOrbits u, cellKey x ∈ orbitSupport o := by
  intro x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := (hu.2.2.2.1 x).mp hx
    exact ⟨pieceOrbit s, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      quotientBlock_mem_iff.mpr (orbitUnion_mem.mpr (Or.inl hxs))⟩
  · rintro ⟨o, ho, hx⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp (quotientBlock_mem_iff.mp hx)
    exact (hu.2.2.2.1 x).mpr ⟨p, pieceOrbit_subset hf hs hp, hxp⟩

theorem disjoint_from_rotation {n : ℕ} {u : Tiling} (hu : ferudunTiling n u)
    (hf : ferudunAct turnPerm u = u) :
    ∀ p ∈ rotationOrbits u, ∀ q ∈ rotationOrbits u, p ≠ q →
      Disjoint (orbitSupport p) (orbitSupport q) := by
  intro p hp q hq hne
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
  rw [support_pieceOrbit, support_pieceOrbit, disjoint_quotientBlock_iff, Finset.disjoint_left]
  intro x hxs hxt
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hxs
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hxt
  have heq := hu.2.2.2.2 a (pieceOrbit_subset hf hs ha) b (pieceOrbit_subset hf ht hb) x hxa hxb
  exact hne (pieceOrbit_eq_of_shared_piece ha (heq ▸ hb))

theorem orbit_sizes_from_moved_rotation {n : ℕ} {u : Tiling} (hu : ferudunTiling n u)
    (hf : ferudunAct turnPerm u = u) (hmoved : ∀ s ∈ u, turnPiece s ≠ s) :
    ∀ o ∈ rotationOrbits u, o.card = 3 ∧ (orbitSupport o).card = n := by
  intro o ho
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ho
  have hd := disjoint_turns_of_moved_piece hu hf hs (hmoved s hs)
  exact ⟨cycleOrbit_has_three turnPiece_thrice (hmoved s hs),
    (block_card_eq_piece_card hd.1 hd.2).trans (hu.2.1 s hs).1⟩

def liftCover (cover : Finset Tiling) : Tiling := cover.biUnion id

theorem lift_exact_cover_back {u : Tiling} (hf : ferudunAct turnPerm u = u) :
    liftCover (rotationOrbits u) = u := by
  ext s
  constructor
  · intro hs
    obtain ⟨o, ho, hso⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ho
    exact pieceOrbit_subset hf ht hso
  · intro hs
    exact Finset.mem_biUnion.mpr ⟨pieceOrbit s, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      cycleOrbit_mem.mpr (Or.inl rfl)⟩

end FerudunRotation

#print axioms FerudunRotation.covers_from_rotation
#print axioms FerudunRotation.disjoint_from_rotation
#print axioms FerudunRotation.orbit_sizes_from_moved_rotation
#print axioms FerudunRotation.lift_exact_cover_back
