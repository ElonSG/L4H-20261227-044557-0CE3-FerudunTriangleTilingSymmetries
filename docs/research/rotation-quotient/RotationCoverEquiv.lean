import RotationExactCover

namespace FerudunRotation

structure RotationCover (n : ℕ) (cover : Finset Tiling) : Prop where
  orbitForm : ∀ o ∈ cover, ∃ s, o = pieceOrbit s ∧ o.card = 3
  pieceSpec : ∀ s ∈ liftCover cover, s.card = n ∧ ferudunConnected s
  sameShape : ∀ s ∈ liftCover cover, ∀ t ∈ liftCover cover, ferudunCongruent s t
  coversBoard : ∀ x, ferudunCell n x ↔ ∃ o ∈ cover, cellKey x ∈ orbitSupport o
  disjointSupports : ∀ o ∈ cover, ∀ p ∈ cover, o ≠ p →
    Disjoint (orbitSupport o) (orbitSupport p)
  disjointInside : ∀ o ∈ cover, ∀ s ∈ o, ∀ t ∈ o, ∀ x ∈ s, x ∈ t → s = t
  orbitCount : n = 3 * cover.card

theorem different_orbits_disjoint {u : Tiling} {o p : Tiling}
    (ho : o ∈ rotationOrbits u) (hp : p ∈ rotationOrbits u) (hne : o ≠ p) :
    Disjoint o p := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ho
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.disjoint_left.mpr (fun _ hs hp => hne (pieceOrbit_eq_of_shared_piece hs hp))

theorem rotation_orbits_exact_cover {n : ℕ} {u : Tiling} (hu : ferudunTiling n u)
    (hf : ferudunAct turnPerm u = u) (hmoved : ∀ s ∈ u, turnPiece s ≠ s) :
    RotationCover n (rotationOrbits u) := by
  have hcard (o : Tiling) (ho : o ∈ rotationOrbits u) : o.card = 3 :=
    (orbit_sizes_from_moved_rotation hu hf hmoved o ho).1
  refine ⟨?_, ?_, ?_, covers_from_rotation hu hf, disjoint_from_rotation hu hf, ?_, ?_⟩
  · intro o ho
    obtain ⟨s, _, h⟩ := Finset.mem_image.mp ho
    exact ⟨s, h.symm, hcard o ho⟩
  · rw [lift_exact_cover_back hf]
    exact hu.2.1
  · rw [lift_exact_cover_back hf]
    exact hu.2.2.1
  · intro o ho s hs t ht x hx hxt
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    exact hu.2.2.2.2 s (pieceOrbit_subset hf hp hs) t (pieceOrbit_subset hf hp ht) x hx hxt
  · have hd : (↑(rotationOrbits u) : Set Tiling).PairwiseDisjoint id := by
      intro o ho p hp hne
      exact different_orbits_disjoint ho hp hne
    have hsum := Finset.card_biUnion hd
    change (liftCover (rotationOrbits u)).card = ∑ o ∈ rotationOrbits u, o.card at hsum
    rw [lift_exact_cover_back hf] at hsum
    rw [← hu.1, hsum]
    rw [Finset.sum_congr rfl hcard]; simp [Nat.mul_comm]

theorem no_overlap_of_cover {n : ℕ} {cover : Finset Tiling}
    (h : RotationCover n cover)
    {o p : Tiling} (ho : o ∈ cover) (hp : p ∈ cover) (hne : o ≠ p) :
    Disjoint o p := by
  refine Finset.disjoint_left.mpr ?_
  intro s hs hsp
  have hsu : s ∈ liftCover cover := Finset.mem_biUnion.mpr ⟨o, ho, hs⟩
  obtain ⟨x, hx⟩ := (h.pieceSpec s hsu).2.1
  have hx₁ : cellKey x ∈ orbitSupport o :=
    Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨s, hs, hx⟩, rfl⟩
  have hx₂ : cellKey x ∈ orbitSupport p :=
    Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨s, hsp, hx⟩, rfl⟩
  exact Finset.disjoint_left.mp (h.disjointSupports o ho p hp hne) hx₁ hx₂

theorem lift_gives_tiling {n : ℕ} {cover : Finset Tiling} (h : RotationCover n cover) :
    ferudunTiling n (liftCover cover) := by
  refine ⟨?_, h.pieceSpec, h.sameShape, ?_, ?_⟩
  · have hd : (↑cover : Set Tiling).PairwiseDisjoint id := by
      intro o ho p hp hne
      exact no_overlap_of_cover h ho hp hne
    calc
      (liftCover cover).card = ∑ u ∈ cover, u.card := Finset.card_biUnion hd
      _ = n := by
        rw [h.orbitCount]
        have he (o : Tiling) (ho : o ∈ cover) : o.card = 3 := (h.orbitForm o ho).choose_spec.2
        rw [Finset.sum_congr rfl he]; simp [Nat.mul_comm]
  · intro x
    constructor
    · intro hx
      obtain ⟨o, ho, hkey⟩ := (h.coversBoard x).mp hx
      obtain ⟨s, rfl, _⟩ := h.orbitForm o ho
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp (quotientBlock_mem_iff.mp hkey)
      exact ⟨p, Finset.mem_biUnion.mpr ⟨pieceOrbit s, ho, hp⟩, hxp⟩
    · rintro ⟨s, hs, hx⟩
      obtain ⟨o, ho, hso⟩ := Finset.mem_biUnion.mp hs
      exact (h.coversBoard x).mpr ⟨o, ho, Finset.mem_image.mpr
        ⟨x, Finset.mem_biUnion.mpr ⟨s, hso, hx⟩, rfl⟩⟩
  · intro s hs t ht x hx hxt
    obtain ⟨o, ho, hso⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨p, hp, htp⟩ := Finset.mem_biUnion.mp ht
    by_cases heq : o = p
    · exact h.disjointInside o ho s hso t (heq ▸ htp) x hx hxt
    · have hx₁ : cellKey x ∈ orbitSupport o :=
        Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨s, hso, hx⟩, rfl⟩
      have hx₂ : cellKey x ∈ orbitSupport p :=
        Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨t, htp, hxt⟩, rfl⟩
      exact False.elim (Finset.disjoint_left.mp (h.disjointSupports o ho p hp heq) hx₁ hx₂)

theorem lifted_cover_fixed {n : ℕ} {cover : Finset Tiling} (h : RotationCover n cover) :
    ferudunAct turnPerm (liftCover cover) = liftCover cover := by
  ext p
  constructor
  · intro hp
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ liftCover cover, turnPiece s = p := Finset.mem_image.mp hp
    obtain ⟨o, ho, hso⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨t, rfl, _⟩ := h.orbitForm o ho
    have he : pieceOrbit s = pieceOrbit t := (cycleOrbit_eq_iff turnPiece_thrice).mpr hso
    have hnext : turnPiece s ∈ pieceOrbit s := mem_pieceOrbit.mpr (Or.inr (Or.inl rfl))
    exact Finset.mem_biUnion.mpr ⟨pieceOrbit t, ho, he ▸ hnext⟩
  · intro hp
    obtain ⟨o, ho, hpo⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨t, rfl, _⟩ := h.orbitForm o ho
    have he : pieceOrbit p = pieceOrbit t := (cycleOrbit_eq_iff turnPiece_thrice).mpr hpo
    have htwo : turnPiece (turnPiece p) ∈ pieceOrbit p := mem_pieceOrbit.mpr (Or.inr (Or.inr rfl))
    exact Finset.mem_image.mpr ⟨turnPiece (turnPiece p),
      Finset.mem_biUnion.mpr ⟨pieceOrbit t, ho, he ▸ htwo⟩, turnPiece_thrice p⟩

theorem lifted_pieces_move {n : ℕ} {cover : Finset Tiling} (h : RotationCover n cover)
    {s : Piece} (hs : s ∈ liftCover cover) : turnPiece s ≠ s := by
  obtain ⟨o, ho, hso⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨t, rfl, hcount⟩ := h.orbitForm o ho
  have he : pieceOrbit s = pieceOrbit t := (cycleOrbit_eq_iff turnPiece_thrice).mpr hso
  intro hfixed
  rw [← he] at hcount
  simp [pieceOrbit, cycleOrbit, hfixed] at hcount

theorem lift_recovers_cover {n : ℕ} {cover : Finset Tiling} (h : RotationCover n cover) :
    rotationOrbits (liftCover cover) = cover := by
  ext o
  constructor
  · intro ho
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨p, hp, hsp⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨t, rfl, _⟩ := h.orbitForm p hp
    have he : pieceOrbit s = pieceOrbit t := (cycleOrbit_eq_iff turnPiece_thrice).mpr hsp
    exact he.symm ▸ hp
  · intro ho
    obtain ⟨s, rfl, _⟩ := h.orbitForm o ho
    exact Finset.mem_image.mpr ⟨s, Finset.mem_biUnion.mpr ⟨pieceOrbit s, ho,
      mem_pieceOrbit.mpr (Or.inl rfl)⟩, rfl⟩

def fixedMovedTilingEquivCover (n : ℕ) :
    {u : Tiling // ferudunTiling n u ∧ ferudunAct turnPerm u = u ∧
      ∀ s ∈ u, turnPiece s ≠ s} ≃
    {cover : Finset Tiling // RotationCover n cover} where
  toFun u := ⟨rotationOrbits u.val, rotation_orbits_exact_cover u.property.1
    u.property.2.1 u.property.2.2⟩
  invFun c := ⟨liftCover c.val, lift_gives_tiling c.property, lifted_cover_fixed c.property,
    fun _ hs => lifted_pieces_move c.property hs⟩
  left_inv u := Subtype.ext (lift_exact_cover_back u.property.2.1)
  right_inv c := Subtype.ext (lift_recovers_cover c.property)

end FerudunRotation

#print axioms FerudunRotation.fixedMovedTilingEquivCover
