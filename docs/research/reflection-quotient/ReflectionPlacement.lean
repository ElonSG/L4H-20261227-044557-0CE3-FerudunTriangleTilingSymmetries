import ReflectionSize
import Mathlib.Data.Fintype.Perm

namespace FerudunReflection

def fullBoard (n : ℕ) : Piece := orbitBlock (halfBoard n)

theorem fullBoard_mem {n : ℕ} {x : Cell} : x ∈ fullBoard n ↔ ferudunCell n x := by
  have hmirror {y : Cell} (h : ferudunCell n y) : ferudunCell n (mirrorCell y) := by
    obtain ⟨hsum, r, hr, h⟩ := h
    refine ⟨?_, r, hr, ?_⟩
    · simp only [mirrorCell_zero, mirrorCell_one, mirrorCell_two]
      omega
    · intro i
      exact h (Equiv.swap 0 1 i)
  change x ∈ halfBoard n ∪ mirrorPiece (halfBoard n) ↔ _
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (halfBoard_mem.mp hx).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hmirror (halfBoard_mem.mp hy).1
  · intro hx
    by_cases h : x 0 ≤ x 1
    · exact Finset.mem_union_left _ (halfBoard_mem.mpr ⟨hx, h⟩)
    · have hy : mirrorCell x ∈ halfBoard n := by
        exact halfBoard_mem.mpr ⟨hmirror hx, by simpa using le_of_lt (lt_of_not_ge h)⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨mirrorCell x, hy, mirrorCell_involutive x⟩)

theorem orbitBlock_fold_eq {s : Piece} (h : mirrorPiece s = s) :
    orbitBlock (s.image halfRep) = s := by
  ext x
  constructor
  · intro hx
    have hrep {y : Cell} (hy : y ∈ s) : halfRep y ∈ s := by
      unfold halfRep
      split
      · exact hy
      · rw [← h]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hrep hy
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hrepz := hrep hz
      rw [← h]
      exact Finset.mem_image.mpr ⟨halfRep z, hrepz, rfl⟩
  · intro hx
    by_cases hhalf : x 0 ≤ x 1
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, by simp [halfRep, hhalf]⟩)
    · have hh : mirrorCell (halfRep x) = x := by
        simp only [halfRep, ite_eq_right hhalf, mirrorCell_involutive x]
      have hrep : halfRep x ∈ s.image halfRep := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨halfRep x, hrep, hh⟩)

theorem initial_subset_candidate {board : Finset Cell} {bound fuel : ℕ} {initial s : Piece}
    (hs : s ∈ candidates board bound initial fuel) : initial ⊆ s := by
  induction fuel generalizing s with
  | zero =>
    have heq : s = initial := Finset.mem_singleton.mp hs
    exact heq ▸ Finset.Subset.refl initial
  | succ fuel ih =>
    obtain ⟨p, hp, hps⟩ := Finset.mem_biUnion.mp hs
    rcases Finset.mem_insert.mp hps with he | he
    · exact he ▸ ih hp
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
      exact (ih hp).trans (Finset.subset_insert x p)

theorem enumerated_corner_fixed {n : ℕ} {u : Finset Piece} {s : Piece}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u)
    (hs : s ∈ u) (h : s.image halfRep ∈ invariantCornerCandidates n) :
    corner n ∈ s ∧ mirrorPiece s = s := by
  have hcorner := initial_subset_candidate (Finset.mem_filter.mp h).1 (Finset.mem_singleton_self (corner n))
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hcorner
  have hh : halfRep (corner n) = corner n := by simp [halfRep, corner]
  have hm : mirrorCell (corner n) = corner n := (mirrorCell_eq_self_iff _).mpr rfl
  have heq' := halfRep_eq_iff.mp (heq.trans hh.symm)
  have hx' : corner n ∈ s := by
    simp only [hm, or_self] at heq'
    exact heq' ▸ hx
  exact ⟨hx', unique_piece_fixed_of_cell_fixed hu hf hs hx' hm⟩

def transform (σ : Equiv.Perm (Fin 3)) (e : ℤ) (anchor target : Cell) (x : Cell) : Cell :=
  fun i => e * x (σ i) + (target i - e * anchor (σ i))

def fullPlacements (n : ℕ) (s : Piece) : Finset Piece :=
  Finset.univ.biUnion fun σ : Equiv.Perm (Fin 3) =>
    ({1, -1} : Finset ℤ).biUnion fun e =>
      (((fullBoard n).filter fun target : Cell =>
        ∀ i, (target i - e * corner n (σ i)) % 3 = 0).image
        (fun target => s.image (transform σ e (corner n) target))).filter
          fun t => t ⊆ fullBoard n

theorem placement_enumerated {n : ℕ} {s t : Piece}
    (hc : corner n ∈ s) (hcongruent : ferudunCongruent s t)
    (hinside : t ⊆ fullBoard n) : t ∈ fullPlacements n s := by
  obtain ⟨σ, e, b, he, hb⟩ := hcongruent
  let target : Cell := fun i => e * corner n (σ i) + 3 * b i
  have htarget : target ∈ fullBoard n := hinside (hb ▸
    Finset.mem_image.mpr ⟨corner n, hc, rfl⟩)
  have hmod (i : Fin 3) : (target i - e * corner n (σ i)) % 3 = 0 := by
    dsimp [target]
    omega
  have heq : (fun x : Cell => fun i => e * x (σ i) + 3 * b i) =
      transform σ e (corner n) target := by
    funext x i
    dsimp [transform, target]
    ring
  have hsign : e ∈ ({1, -1} : Finset ℤ) := by simpa using he
  exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨e, hsign, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨target, Finset.mem_filter.mpr ⟨htarget, hmod⟩, heq ▸ hb⟩, hinside⟩⟩⟩

def candidateBlocks (n : ℕ) (s : Piece) : Finset Piece :=
  ((fullPlacements n s).filter fun p => mirrorPiece p = p ∨ Disjoint p (mirrorPiece p)).image
    fun p => (orbitBlock p).image halfRep

theorem all_orbits_enumerated {n : ℕ} {u : Finset Piece} {s : Piece}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u)
    (hs : s ∈ u) (hc : corner n ∈ s) :
    ∀ b ∈ u.image orbitBlock, b.image halfRep ∈ candidateBlocks n s := by
  intro b hb
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
  have hinside : p ⊆ fullBoard n := by
    intro x hx
    exact fullBoard_mem.mpr ((hu.2.2.2.1 x).mpr ⟨p, hp, hx⟩)
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
    ⟨placement_enumerated hc (hu.2.2.1 s hs p hp) hinside, pair_or_fixed hu hf hp⟩, rfl⟩

end FerudunReflection

#print axioms FerudunReflection.placement_enumerated
#print axioms FerudunReflection.all_orbits_enumerated
