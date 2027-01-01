import RotationCoverEquiv

namespace FerudunRotation

theorem fixed_orbit_is_singleton {s : Piece} (h : turnPiece s = s) :
    pieceOrbit s = {s} := by
  simp [pieceOrbit, cycleOrbit, h]

theorem moved_pieces_of_at_most_one_fixed {n : ℕ} {u : Tiling}
    (hu : ferudunTiling n u) (hf : ferudunAct turnPerm u = u)
    (hn : 3 ∣ n)
    (uniqueFixed : ∀ a ∈ u, ∀ b ∈ u, turnPiece a = a → turnPiece b = b → a = b) :
    ∀ s ∈ u, turnPiece s ≠ s := by
  let os := rotationOrbits u
  let singleton := os.filter (fun o => o.card = 1)
  let triple := os.filter (fun o => o.card = 3)
  have allowed {o : Tiling} (ho : o ∈ os) : o.card = 1 ∨ o.card = 3 := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ho
    by_cases he : turnPiece s = s
    · exact Or.inl (by simp [fixed_orbit_is_singleton he])
    · exact Or.inr (cycleOrbit_has_three turnPiece_thrice he)
  have hsplit : os = singleton ∪ triple := by
    ext o
    simp only [singleton, triple, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ho
      rcases allowed ho with hone | hthree
      · exact Or.inl ⟨ho, hone⟩
      · exact Or.inr ⟨ho, hthree⟩
    · exact fun h => h.elim And.left And.left
  have hdis : Disjoint singleton triple := by
    apply Finset.disjoint_left.mpr
    intro o ho ht
    exact (by decide : (1 : ℕ) ≠ 3) ((Finset.mem_filter.mp ho).2.symm.trans (Finset.mem_filter.mp ht).2)
  have horbDis : (↑os : Set Tiling).PairwiseDisjoint id := by
    intro o ho p hp hne
    exact different_orbits_disjoint ho hp hne
  have hcard : n = singleton.card + 3 * triple.card := by
    have ho := Finset.card_biUnion horbDis
    change (liftCover os).card = ∑ o ∈ os, o.card at ho
    change (liftCover (rotationOrbits u)).card = _ at ho
    rw [lift_exact_cover_back hf, hu.1, hsplit, Finset.sum_union hdis] at ho
    have h₁ : ∑ o ∈ singleton, o.card = singleton.card := by
      rw [Finset.sum_congr rfl (fun _ ho => (Finset.mem_filter.mp ho).2)]
      simp [singleton]
    have h₃ : ∑ o ∈ triple, o.card = 3 * triple.card := by
      rw [Finset.sum_congr rfl (fun _ ho => (Finset.mem_filter.mp ho).2)]
      simp [Nat.mul_comm, triple]
    rw [h₁, h₃] at ho
    exact ho
  have hsingle (o : Tiling) (ho : o ∈ singleton) :
      ∃ s ∈ u, turnPiece s = s ∧ o = {s} := by
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp ho
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    have hfix : turnPiece s = s := by
      by_contra hne
      have hthree := cycleOrbit_has_three turnPiece_thrice hne
      change (pieceOrbit s).card = 3 at hthree
      omega
    exact ⟨s, hs, hfix, fixed_orbit_is_singleton hfix⟩
  have hle : singleton.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro o ho p hp
    obtain ⟨s, hs, hsf, rfl⟩ := hsingle o ho
    obtain ⟨t, ht, htf, rfl⟩ := hsingle p hp
    rw [uniqueFixed s hs t ht hsf htf]
  have hzero : singleton.card = 0 := by
    obtain ⟨k, hk⟩ := hn
    omega
  intro s hs hfix
  have hm : pieceOrbit s ∈ singleton := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      by simp [fixed_orbit_is_singleton hfix]⟩
  exact (by omega : ¬ 0 < singleton.card) (Finset.card_pos.mpr ⟨pieceOrbit s, hm⟩)

end FerudunRotation

#print axioms FerudunRotation.moved_pieces_of_at_most_one_fixed
