import RotationCenterBound

namespace FerudunRotation

theorem turn_invariant_twelve_contains_central_cell {s : Piece}
    (hboard : ∀ x ∈ s, ferudunCell 12 x) (hconn : ferudunConnected s)
    (hcard : s.card = 12) (hturn : turnPiece s = s) :
    (![10,13,13] : Cell) ∈ s := by
  by_contra hnc
  have hno (x : Cell) (hx : x ∈ s) : x ∉ centralOrbit := by
    intro hcenter
    have hkey : cellKey x = centralOrbit := (cycleOrbit_eq_iff turnCell_thrice).mpr hcenter
    have hmem : centralOrbit ∈ s.image cellKey := Finset.mem_image.mpr ⟨x,hx,hkey⟩
    have hset := key_fiber_eq hturn hmem
    have hcentral : (![10,13,13] : Cell) ∈ centralOrbit := cycleOrbit_mem.mpr (Or.inl rfl)
    rw [← hset] at hcentral
    exact hnc (Finset.mem_filter.mp hcentral).1
  obtain ⟨x,y,hxy,hk,p,hp⟩ := twelve_turn_invariant_implies_short_path hboard hconn hcard hturn
  exact short_exterior_turn_impossible hboard hno hxy hk p hp

theorem side_twelve_all_pieces_moved {u : Tiling} (hu : ferudunTiling 12 u)
    (hf : ferudunAct turnPerm u = u) : ∀ s ∈ u, turnPiece s ≠ s := by
  apply moved_pieces_of_at_most_one_fixed hu hf (by decide +kernel : 3 ∣ (12 : ℕ))
  intro a ha b hb hfa hfb
  have hboard (s : Piece) (hs : s ∈ u) : ∀ x ∈ s, ferudunCell 12 x :=
    fun x hx => (hu.2.2.2.1 x).mpr ⟨s,hs,hx⟩
  have ha' := turn_invariant_twelve_contains_central_cell (hboard a ha)
    (hu.2.1 a ha).2 (hu.2.1 a ha).1 hfa
  have hb' := turn_invariant_twelve_contains_central_cell (hboard b hb)
    (hu.2.1 b hb).2 (hu.2.1 b hb).1 hfb
  exact hu.2.2.2.2 a ha b hb _ ha' hb'

def sideTwelveRotationEquivCover :
    {u : Tiling // ferudunTiling 12 u ∧ ferudunAct turnPerm u = u} ≃
    {cover : Finset Tiling // RotationCover 12 cover} where
  toFun u := fixedMovedTilingEquivCover 12
    ⟨u.val, u.property.1, u.property.2, side_twelve_all_pieces_moved u.property.1 u.property.2⟩
  invFun c := ⟨liftCover c.val, lift_gives_tiling c.property, lifted_cover_fixed c.property⟩
  left_inv u := Subtype.ext (lift_exact_cover_back u.property.2)
  right_inv c := Subtype.ext (lift_recovers_cover c.property)

end FerudunRotation

#print axioms FerudunRotation.side_twelve_all_pieces_moved
#print axioms FerudunRotation.sideTwelveRotationEquivCover
