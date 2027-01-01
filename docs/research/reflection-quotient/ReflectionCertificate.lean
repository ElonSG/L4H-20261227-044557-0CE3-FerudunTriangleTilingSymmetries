import ReflectionSearch

namespace FerudunReflection

inductive CoverRefutation where
  | node (pivot : Cell) (children : List (Piece × CoverRefutation))

def checkRefutation (options : Piece → Cell → Finset Piece) :
    ℕ → Piece → CoverRefutation → Bool
  | 0, _, _ => false
  | fuel + 1, left, .node pivot children =>
    decide (pivot ∈ left) &&
      decide (∀ b ∈ options left pivot,
        ∃ row ∈ children, row.1 = b ∧ checkRefutation options fuel (left \ b) row.2 = true)

theorem checkRefutation_sound {options : Piece → Cell → Finset Piece}
    {left : Piece} {witness : Finset Piece} {certificate : CoverRefutation} {fuel : ℕ}
    (check : checkRefutation options fuel left certificate = true)
    (hsubset : ∀ b ∈ witness, b ⊆ left)
    (hcover : ∀ x ∈ left, ∃ b ∈ witness, x ∈ b)
    (hdisj : ∀ a ∈ witness, ∀ b ∈ witness, a ≠ b → Disjoint a b)
    (hoptions : ∀ r ⊆ left, ∀ x ∈ r, ∀ b ∈ witness, x ∈ b → b ⊆ r → b ∈ options r x) :
    False := by
  induction fuel generalizing left witness certificate with
  | zero => simp [checkRefutation] at check
  | succ fuel ih =>
    cases certificate with
    | node pivot children =>
      simp only [checkRefutation, Bool.and_eq_true_iff, decide_eq_true_eq] at check
      obtain ⟨b, hb, hp⟩ := hcover pivot check.1
      have hin : b ⊆ left := hsubset b hb
      have hlegal := hoptions left (Finset.Subset.refl _) pivot check.1 b hb hp hin
      obtain ⟨row, _, _, hrow⟩ := check.2 b hlegal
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
      have hoptions' : ∀ r ⊆ left \ b, ∀ x ∈ r, ∀ a ∈ witness.erase b,
          x ∈ a → a ⊆ r → a ∈ options r x := by
        intro r hr x hx' a ha hxa har
        exact hoptions r (hr.trans Finset.sdiff_subset) x hx' a (Finset.mem_erase.mp ha).2 hxa har
      exact ih hrow hsub' hcover' hdisj' hoptions'

def enumeratedOptions (n : ℕ) (source : Piece) (left : Piece) (pivot : Cell) : Finset Piece :=
  (candidateBlocks n source).filter fun b => pivot ∈ b ∧ b ⊆ left

theorem check_reflection_certificate_with {n : ℕ} {u : Finset Piece}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u)
    {options : Piece → Cell → Finset Piece} {certificate : CoverRefutation} {fuel : ℕ}
    (hcomplete : ∀ r ⊆ halfBoard n, ∀ x ∈ r, ∀ p ∈ u.image orbitBlock,
      x ∈ p.image halfRep → p.image halfRep ⊆ r → p.image halfRep ∈ options r x)
    (check : checkRefutation options fuel (halfBoard n) certificate = true) :
    False := by
  let witness := (u.image orbitBlock).image (fun b => b.image halfRep)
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
  have hoptions : ∀ r ⊆ halfBoard n, ∀ x ∈ r, ∀ b ∈ witness, x ∈ b →
      b ⊆ r → b ∈ options r x := by
    intro r hr x hxr b hb hx hbr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact hcomplete r hr x hxr p hp hx hbr
  exact checkRefutation_sound check hsubset hcover hdisj hoptions

theorem check_reflection_certificate {n : ℕ} {u : Finset Piece} {s : Piece}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u)
    (hs : s ∈ u) (hc : corner n ∈ s) {certificate : CoverRefutation} {fuel : ℕ}
    (check : checkRefutation (enumeratedOptions n s) fuel (halfBoard n) certificate = true) :
    False := by
  refine check_reflection_certificate_with hu hf ?_ check
  intro r _ x _ p hp hx hpr
  exact Finset.mem_filter.mpr ⟨all_orbits_enumerated hu hf hs hc p hp, hx, hpr⟩

theorem no_swap_fixed_of_certificates {n : ℕ} (hn : 0 < n)
    (certificates : ∀ q ∈ invariantCornerCandidates n,
      ∃ c fuel, checkRefutation (enumeratedOptions n (orbitBlock q)) fuel (halfBoard n) c = true)
    {u : Finset Piece} (hu : ferudunTiling n u) :
    ferudunAct (Equiv.swap 0 1) u ≠ u := by
  intro hf
  obtain ⟨s, hs, hq⟩ := invariant_corner_enumerated hn hu hf
  obtain ⟨hc, hfixed⟩ := enumerated_corner_fixed hu hf hs hq
  obtain ⟨c, fuel, hcert⟩ := certificates (s.image halfRep) hq
  rw [orbitBlock_fold_eq hfixed] at hcert
  exact check_reflection_certificate hu hf hs hc hcert

end FerudunReflection

#print axioms FerudunReflection.checkRefutation_sound
#print axioms FerudunReflection.no_swap_fixed_of_certificates
