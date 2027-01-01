import ReflectionPlacement

namespace FerudunReflection

def orderedCells (n : ℕ) : List Cell :=
  (List.range (3*n)).flatMap fun a => (List.range (3*n)).map (coord n a)

def exactCover (points : List Cell) (blocks : Finset Piece) : ℕ → Piece → Bool
  | 0, left => decide (left = ∅)
  | fuel + 1, left =>
    match points.find? (fun x => decide (x ∈ left)) with
    | none => true
    | some x =>
      decide ((blocks.filter fun b => x ∈ b ∧ b ⊆ left ∧
        exactCover points blocks fuel (left \ b) = true).Nonempty)

theorem exactCover_complete {points : List Cell} {blocks witness : Finset Piece} {left : Piece} {fuel : ℕ}
    (hbound : left.card ≤ fuel) (hblocks : witness ⊆ blocks)
    (hsubset : ∀ b ∈ witness, b ⊆ left)
    (hcover : ∀ x ∈ left, ∃ b ∈ witness, x ∈ b)
    (hdisj : ∀ a ∈ witness, ∀ b ∈ witness, a ≠ b → Disjoint a b) :
    exactCover points blocks fuel left = true := by
  induction fuel generalizing left witness with
  | zero =>
    have hempty : left = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [exactCover, hempty]
  | succ fuel ih =>
    unfold exactCover
    cases hfirst : points.find? (fun x => decide (x ∈ left)) with
    | none => rfl
    | some x =>
      have hx : x ∈ left := of_decide_eq_true (List.find?_some (p := fun y => decide (y ∈ left)) hfirst)
      obtain ⟨b, hb, hbx⟩ := hcover x hx
      have hin : b ⊆ left := hsubset b hb
      have hcard : (left \ b).card ≤ fuel := by
        have hc := Finset.card_sdiff_add_card_eq_card hin
        have hb' : 0 < b.card := Finset.card_pos.mpr ⟨x, hbx⟩
        omega
      have hsub' : ∀ a ∈ witness.erase b, a ⊆ left \ b := by
        intro a ha
        obtain ⟨hab, ha⟩ := Finset.mem_erase.mp ha
        intro y hy
        exact Finset.mem_sdiff.mpr ⟨hsubset a ha hy, Finset.disjoint_left.mp (hdisj a ha b hb hab) hy⟩
      have hcover' : ∀ y ∈ left \ b, ∃ a ∈ witness.erase b, y ∈ a := by
        intro y hy
        obtain ⟨a, ha, hay⟩ := hcover y (Finset.mem_sdiff.mp hy).1
        have hab : a ≠ b := fun he => (Finset.mem_sdiff.mp hy).2 (he ▸ hay)
        exact ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, hay⟩
      have hdisj' : ∀ a ∈ witness.erase b, ∀ c ∈ witness.erase b, a ≠ c → Disjoint a c := by
        intro a ha c hc hac
        exact hdisj a (Finset.mem_erase.mp ha).2 c (Finset.mem_erase.mp hc).2 hac
      apply decide_eq_true
      refine ⟨b, Finset.mem_filter.mpr ⟨hblocks hb, hbx, hin, ?_⟩⟩
      exact ih hcard ((Finset.erase_subset _ _).trans hblocks) hsub' hcover' hdisj'

def possibleReflection (n : ℕ) : Bool :=
  decide (((invariantCornerCandidates n).filter fun q =>
    exactCover (orderedCells n) (candidateBlocks n (orbitBlock q)) (halfBoard n).card (halfBoard n) = true).Nonempty)

theorem frozen_tiling_implies_possible {n : ℕ}
    (hn : 0 < n) {u : Finset Piece}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u) :
    possibleReflection n = true := by
  obtain ⟨s, hs, hq⟩ := invariant_corner_enumerated hn hu hf
  obtain ⟨hc, hfixed⟩ := enumerated_corner_fixed hu hf hs hq
  have hrec : orbitBlock (s.image halfRep) = s := orbitBlock_fold_eq hfixed
  apply decide_eq_true
  refine ⟨s.image halfRep, Finset.mem_filter.mpr ⟨hq, ?_⟩⟩
  rw [hrec]
  let witness := (u.image orbitBlock).image (fun b => b.image halfRep)
  have hblocks : witness ⊆ candidateBlocks n s := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact all_orbits_enumerated hu hf hs hc p hp
  have hsubset : ∀ b ∈ witness, b ⊆ halfBoard n := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact halfRep_mem_halfBoard ((orbitBlocks_cover hu hf y).mpr ⟨p, hp, hy⟩)
  have hcover : ∀ x ∈ halfBoard n, ∃ b ∈ witness, x ∈ b := by
    intro x hx
    have hx' := halfBoard_mem.mp hx
    obtain ⟨b, hb, hbmem⟩ := (tiling_gives_reflection_quotient hu hf).1 x hx'.1
    have hrep : halfRep x = x := by simp [halfRep, hx'.2]
    exact ⟨b.image halfRep, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hrep ▸ hbmem⟩
  have hdisj : ∀ a ∈ witness, ∀ b ∈ witness, a ≠ b → Disjoint a b := by
    intro a ha b hb hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    exact (tiling_gives_reflection_quotient hu hf).2 p hp q hq
      (fun h => hne (congrArg (fun b => b.image halfRep) h))
  exact exactCover_complete (le_refl _) hblocks hsubset hcover hdisj

theorem no_swap_fixed_of_search {n : ℕ} (hn : 0 < n) (h : possibleReflection n = false)
    {u : Finset Piece} (hu : ferudunTiling n u) :
    ferudunAct (Equiv.swap 0 1) u ≠ u := by
  intro hf
  have he := frozen_tiling_implies_possible hn hu hf
  rw [h] at he
  contradiction

end FerudunReflection

#print axioms FerudunReflection.exactCover_complete
#print axioms FerudunReflection.no_swap_fixed_of_search
