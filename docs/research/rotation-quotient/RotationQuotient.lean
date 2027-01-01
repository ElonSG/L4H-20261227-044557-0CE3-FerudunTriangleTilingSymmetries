import RotationCells

namespace FerudunRotation

theorem turnPiece_thrice (s : Piece) : turnPiece (turnPiece (turnPiece s)) = s := by
  unfold turnPiece
  rw [Finset.image_image, Finset.image_image]
  convert Finset.image_id (s := s) using 2
  funext x
  exact turnCell_thrice x

def pieceOrbit (s : Piece) : Tiling := cycleOrbit turnPiece s

def orbitUnion (s : Piece) : Piece := (pieceOrbit s).biUnion id

def quotientBlock (s : Piece) : Finset Piece := (orbitUnion s).image cellKey

theorem orbitUnion_rotate (s : Piece) : orbitUnion (turnPiece s) = orbitUnion s := by
  unfold orbitUnion pieceOrbit
  rw [cycleOrbit_rotate turnPiece_thrice]

theorem orbitUnion_mem {x : Cell} {s : Piece} :
    x ∈ orbitUnion s ↔ x ∈ s ∨ x ∈ turnPiece s ∨ x ∈ turnPiece (turnPiece s) := by
  unfold orbitUnion pieceOrbit
  constructor
  · intro h
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp h
    rcases cycleOrbit_mem.mp ht with (rfl | rfl | rfl)
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  · intro h
    rcases h with h | h | h
    · exact Finset.mem_biUnion.mpr ⟨s, cycleOrbit_mem.mpr (Or.inl rfl), h⟩
    · exact Finset.mem_biUnion.mpr ⟨turnPiece s, cycleOrbit_mem.mpr (Or.inr (Or.inl rfl)), h⟩
    · exact Finset.mem_biUnion.mpr ⟨turnPiece (turnPiece s),
        cycleOrbit_mem.mpr (Or.inr (Or.inr rfl)), h⟩

theorem turn_closed_orbitUnion {x : Cell} {s : Piece} (h : x ∈ orbitUnion s) :
    turnCell x ∈ orbitUnion s := by
  rcases orbitUnion_mem.mp h with hx | hx | hx
  · exact orbitUnion_mem.mpr (Or.inr (Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
  · exact orbitUnion_mem.mpr (Or.inr (Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
  · have h' : turnCell x ∈ turnPiece (turnPiece (turnPiece s)) :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    exact orbitUnion_mem.mpr (Or.inl (turnPiece_thrice s ▸ h'))

theorem quotientBlock_mem_iff {x : Cell} {s : Piece} :
    cellKey x ∈ quotientBlock s ↔ x ∈ orbitUnion s := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
    rcases cycleOrbit_mem.mp ((cycleOrbit_eq_iff turnCell_thrice).mp hyx.symm) with
      hx | hx | hx
    · exact hx ▸ hy
    · exact hx ▸ turn_closed_orbitUnion hy
    · exact hx ▸ turn_closed_orbitUnion (turn_closed_orbitUnion hy)
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, rfl⟩

theorem disjoint_quotientBlock_iff {s t : Piece} :
    Disjoint (quotientBlock s) (quotientBlock t) ↔ Disjoint (orbitUnion s) (orbitUnion t) := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h x hx ht
    exact h (quotientBlock_mem_iff.mpr hx) (quotientBlock_mem_iff.mpr ht)
  · intro h key hkey ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hkey
    exact h hx (quotientBlock_mem_iff.mp ht)

theorem block_matches_piece_keys (s : Piece) : quotientBlock s = s.image cellKey := by
  ext key
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    rcases orbitUnion_mem.mp hx with hx | hx | hx
    · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨y, hy, (cycleOrbit_rotate turnCell_thrice y).symm⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨z, hz, ?_⟩
      unfold cellKey
      rw [cycleOrbit_rotate turnCell_thrice, cycleOrbit_rotate turnCell_thrice]
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact quotientBlock_mem_iff.mpr (orbitUnion_mem.mpr (Or.inl hx))

theorem block_card_eq_piece_card {s : Piece}
    (h₁ : Disjoint s (turnPiece s)) (h₂ : Disjoint s (turnPiece (turnPiece s))) :
    (quotientBlock s).card = s.card := by
  rw [block_matches_piece_keys, Finset.card_image_of_injOn]
  intro x hx y hy he
  rcases cycleOrbit_mem.mp ((cycleOrbit_eq_iff turnCell_thrice).mp he) with hx' | hx' | hx'
  · exact hx'
  · exact False.elim (Finset.disjoint_left.mp h₁ hx
      (Finset.mem_image.mpr ⟨y, hy, hx'.symm⟩))
  · exact False.elim (Finset.disjoint_left.mp h₂ hx (Finset.mem_image.mpr
      ⟨turnCell y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, hx'.symm⟩))

end FerudunRotation

#print axioms FerudunRotation.disjoint_quotientBlock_iff
#print axioms FerudunRotation.block_card_eq_piece_card
