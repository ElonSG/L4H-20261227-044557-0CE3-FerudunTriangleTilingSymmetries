import ReflectionForbiddenOptions
import CornerFrontierChecked

namespace FerudunReflection

theorem checkCovered_leaf {n : ℕ} {source covered : Piece} {pivot : Cell}
    (hp : pivot ∈ halfBoard n \ covered)
    (he : avoidingOptions n source covered pivot = ∅) :
    checkCovered n source 1 covered (.node pivot []) = true := by
  simp [checkCovered, hp, he]

theorem checkCovered_single {n fuel : ℕ} {source covered b : Piece} {pivot : Cell}
    {c : CoverRefutation}
    (hp : pivot ∈ halfBoard n \ covered)
    (he : avoidingOptions n source covered pivot ⊆ {b})
    (hchild : checkCovered n source fuel (covered ∪ b) c = true) :
    checkCovered n source (fuel + 1) covered (.node pivot [(b,c)]) = true := by
  simp only [checkCovered, Bool.and_eq_true_iff, decide_eq_true_eq]
  refine ⟨hp, ?_⟩
  intro block hblock
  have eq : block = b := Finset.mem_singleton.mp (he hblock)
  exact ⟨(b,c), by simp, eq.symm, eq.symm ▸ hchild⟩

theorem forced_corner_rest_refutation {n : ℕ} {u : Finset Piece} {s : Piece}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u)
    (hs : s ∈ u) (fixed : mirrorPiece s = s) {fuel : ℕ} {c : CoverRefutation}
    (h : checkCovered n s fuel (s.image halfRep) c = true) :
    False := by
  let covered := s.image halfRep
  let remaining := halfBoard n \ covered
  let all := (u.image orbitBlock).image (fun b => b.image halfRep)
  let witness := all.erase covered
  have hcovered : covered ∈ all := by
    have hs' : orbitBlock s = s := by simp [orbitBlock, fixed]
    exact Finset.mem_image.mpr ⟨orbitBlock s, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      congrArg (fun b => b.image halfRep) hs'⟩
  have hallDisj {a b : Piece} (ha : a ∈ all) (hb : b ∈ all) (hne : a ≠ b) : Disjoint a b := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    exact (tiling_gives_reflection_quotient hu hf).2 p hp q hq
      (fun h => hne (congrArg (fun t => t.image halfRep) h))
  have hsubset : ∀ b ∈ witness, b ⊆ remaining := by
    intro b hb x hx
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    have hn := Finset.disjoint_left.mp (hallDisj hb hcovered hne) hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr
      ⟨halfRep_mem_halfBoard ((orbitBlocks_cover hu hf y).mpr ⟨p, hp, hy⟩), hn⟩
  have hcover : ∀ x ∈ remaining, ∃ b ∈ witness, x ∈ b := by
    intro x hx
    obtain ⟨hx, hnc⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hcell, hle⟩ := halfBoard_mem.mp hx
    obtain ⟨v, hv, hxv⟩ := (tiling_gives_reflection_quotient hu hf).1 x hcell
    have hrep : halfRep x = x := by simp [halfRep, hle]
    have ha : v.image halfRep ∈ all := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hmem : x ∈ v.image halfRep := hrep ▸ hxv
    have hne : v.image halfRep ≠ covered := fun he => hnc (he ▸ hmem)
    exact ⟨v.image halfRep, Finset.mem_erase.mpr ⟨hne, ha⟩, hmem⟩
  have hdisj : ∀ a ∈ witness, ∀ b ∈ witness, a ≠ b → Disjoint a b := by
    intro a ha b hb
    exact hallDisj (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2
  have hoptions : ∀ r ⊆ remaining, ∀ x ∈ r, ∀ b ∈ witness,
      x ∈ b → b ⊆ r → b ∈ localOptions n s r x := by
    intro r hr x hx b hb hxb hbr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hb).2
    have hr' : r ⊆ halfBoard n := hr.trans Finset.sdiff_subset
    exact reflection_local_options_complete hu hf hs r hr' x hx v hv hxb hbr
  exact checkRefutation_sound (checkCovered_implies_local h) hsubset hcover hdisj hoptions

theorem no_swap_fixed_of_forced_corner_certificates {n : ℕ}
    {states terminal : Finset Piece} (hn : 0 < n) (closed : verifiedCornerStates n states terminal = true)
    (certificates : ∀ q ∈ terminal, ∃ c fuel,
      checkCovered n (orbitBlock q) fuel q c = true)
    {u : Finset Piece} (hu : ferudunTiling n u) :
    ferudunAct (Equiv.swap 0 1) u ≠ u := by
  intro hf
  obtain ⟨s, hs, hq⟩ := invariant_corner_enumerated hn hu hf
  have terminalMembership := frontier_complete hn closed hq
  obtain ⟨_, hfixed⟩ := enumerated_corner_fixed hu hf hs hq
  obtain ⟨c, fuel, hcheck⟩ := certificates (s.image halfRep) terminalMembership
  rw [orbitBlock_fold_eq hfixed] at hcheck
  exact forced_corner_rest_refutation hu hf hs hfixed hcheck

end FerudunReflection

#print axioms FerudunReflection.no_swap_fixed_of_forced_corner_certificates
