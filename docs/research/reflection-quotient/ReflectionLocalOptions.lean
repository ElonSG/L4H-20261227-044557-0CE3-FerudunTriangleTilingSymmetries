import ReflectionCertificate

namespace FerudunReflection

def legalOrbitBlock (n : ℕ) (left : Piece) (p : Piece) : Prop :=
  (∀ x ∈ p, x 0 + x 1 + x 2 = 3 * (n : ℤ) ∧ boardCondition x) ∧ (mirrorPiece p = p ∨ Disjoint p (mirrorPiece p)) ∧
    (orbitBlock p).image halfRep ⊆ left

instance (n : ℕ) (left p : Piece) : Decidable (legalOrbitBlock n left p) := by
  unfold legalOrbitBlock
  infer_instance

def localOptions (n : ℕ) (source left : Piece) (pivot : Cell) : Finset Piece :=
  ((Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion fun σ =>
    ({1, -1} : Finset ℤ).biUnion fun e =>
      (((source.filter fun anchor => ∀ i, (pivot i - e * anchor (σ i)) % 3 = 0).image fun anchor =>
        (source.image (transform σ e anchor pivot))).filter fun p => legalOrbitBlock n left p)).image
    fun p => (orbitBlock p).image halfRep

theorem localOption_complete {n : ℕ} {source p left : Piece} {pivot : Cell}
    (hcongruent : ferudunCongruent source p)
    (hp : legalOrbitBlock n left p) (hpivot : pivot ∈ p) :
    (orbitBlock p).image halfRep ∈ localOptions n source left pivot := by
  obtain ⟨σ, e, b, he, htrans⟩ := hcongruent
  have himage : pivot ∈ source.image (fun x i => e * x (σ i) + 3 * b i) := by rw [htrans]; exact hpivot
  obtain ⟨anchor, ha, hanchorpivot⟩ := Finset.mem_image.mp himage
  have heq : (fun x : Cell => fun i => e * x (σ i) + 3 * b i) =
      transform σ e anchor pivot := by
    funext x i
    dsimp [transform]
    have hh := congrFun hanchorpivot i
    change e * anchor (σ i) + 3 * b i = pivot i at hh
    rw [← hh]
    ring
  have hmod (i : Fin 3) : (pivot i - e * anchor (σ i)) % 3 = 0 := by
    have hh := congrFun hanchorpivot i
    change e * anchor (σ i) + 3 * b i = pivot i at hh
    omega
  have hsign : e ∈ ({1,-1} : Finset ℤ) := by simpa using he
  refine Finset.mem_image.mpr ⟨p, Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨e, hsign, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨anchor, Finset.mem_filter.mpr ⟨ha, hmod⟩, heq ▸ htrans⟩, hp⟩⟩⟩, rfl⟩

theorem reflection_local_options_complete {n : ℕ} {u : Finset Piece} {source : Piece}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u) (hs : source ∈ u) :
    ∀ r ⊆ halfBoard n, ∀ x ∈ r, ∀ p ∈ u.image orbitBlock,
      x ∈ p.image halfRep → p.image halfRep ⊆ r → p.image halfRep ∈ localOptions n source r x := by
  intro r hsub x hx op hop hxp hr
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hop
  have hfblock := orbitBlock_fixed p
  have hrel : halfRep x = x := by simp [halfRep, (halfBoard_mem.mp (hsub hx)).2]
  have hxp' : x ∈ orbitBlock p := (halfRep_mem_image_iff hfblock x).mp (hrel.symm ▸ hxp)
  have hpinside {q : Piece} (hq : q ∈ u) :
      ∀ y ∈ q, y 0 + y 1 + y 2 = 3 * (n : ℤ) ∧ boardCondition y := by
    intro y hy
    obtain ⟨hsum, r, hr, hm⟩ := (hu.2.2.2.1 y).mpr ⟨q, hq, hy⟩
    exact ⟨hsum, (hm 0).1, (hm 1).1, (hm 2).1, (hm 0).2 ▸ hr,
      (hm 1).2.trans (hm 0).2.symm, (hm 2).2.trans (hm 0).2.symm⟩
  rcases Finset.mem_union.mp hxp' with h | h
  · exact localOption_complete (hu.2.2.1 source hs p hp)
      ⟨hpinside hp, pair_or_fixed hu hf hp, hr⟩ h
  · have hpm := mirrorPiece_mem hf hp
    rw [← orbitBlock_mirror p]
    exact localOption_complete (hu.2.2.1 source hs (mirrorPiece p) hpm)
      ⟨hpinside hpm, pair_or_fixed hu hf hpm, orbitBlock_mirror p ▸ hr⟩ h

theorem no_swap_fixed_of_local_certificates {n : ℕ} (hn : 0 < n)
    (certificates : ∀ q ∈ invariantCornerCandidates n,
      ∃ c fuel, checkRefutation (localOptions n (orbitBlock q)) fuel (halfBoard n) c = true)
    {u : Finset Piece} (hu : ferudunTiling n u) :
    ferudunAct (Equiv.swap 0 1) u ≠ u := by
  intro hf
  obtain ⟨s, hs, hq⟩ := invariant_corner_enumerated hn hu hf
  obtain ⟨_, hfixed⟩ := enumerated_corner_fixed hu hf hs hq
  obtain ⟨c, fuel, hcert⟩ := certificates (s.image halfRep) hq
  rw [orbitBlock_fold_eq hfixed] at hcert
  exact check_reflection_certificate_with hu hf (reflection_local_options_complete hu hf hs) hcert

end FerudunReflection

#print axioms FerudunReflection.reflection_local_options_complete
#print axioms FerudunReflection.no_swap_fixed_of_local_certificates
