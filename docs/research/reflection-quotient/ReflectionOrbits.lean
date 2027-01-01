import ReflectionCover

namespace FerudunReflection

theorem mirrorPiece_involutive : Function.Involutive mirrorPiece := by
  intro s
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp hy
    have hz' : z = x := by
      calc
        z = mirrorCell (mirrorCell z) := (mirrorCell_involutive z).symm
        _ = mirrorCell y := congrArg mirrorCell hyz
        _ = x := hxy
    exact hz' ▸ hz
  · intro hx
    exact Finset.mem_image.mpr ⟨mirrorCell x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      mirrorCell_involutive x⟩

theorem mirrorPiece_mem {u : Finset (Finset (Fin 3 → ℤ))}
    (hf : ferudunAct (Equiv.swap 0 1) u = u)
    {s : Finset (Fin 3 → ℤ)} (hs : s ∈ u) : mirrorPiece s ∈ u := by
  rw [← hf]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

def orbitBlock (s : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℤ) := s ∪ mirrorPiece s

theorem orbitBlock_mirror (s : Finset (Fin 3 → ℤ)) :
    orbitBlock (mirrorPiece s) = orbitBlock s := by
  simp only [orbitBlock, mirrorPiece_involutive s, Finset.union_comm]

theorem orbitBlock_fixed (s : Finset (Fin 3 → ℤ)) :
    mirrorPiece (orbitBlock s) = orbitBlock s := by
  change Finset.image mirrorCell (s ∪ mirrorPiece s) = orbitBlock s
  rw [Finset.image_union]
  change orbitBlock (mirrorPiece s) = orbitBlock s
  exact orbitBlock_mirror s

theorem pair_or_fixed {n : ℕ} {u : Finset (Finset (Fin 3 → ℤ))}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u)
    {s : Finset (Fin 3 → ℤ)} (hs : s ∈ u) : mirrorPiece s = s ∨ Disjoint s (mirrorPiece s) := by
  by_cases he : mirrorPiece s = s
  · exact Or.inl he
  · right
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact he (hu.2.2.2.2 _ (mirrorPiece_mem hf hs) _ hs x hx' hx)

theorem orbitBlocks_cover {n : ℕ} {u : Finset (Finset (Fin 3 → ℤ))}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u) :
    ∀ x, ferudunCell n x ↔ ∃ b ∈ u.image orbitBlock, x ∈ b := by
  intro x
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := (hu.2.2.2.1 x).mp hx
    exact ⟨orbitBlock s, Finset.mem_image.mpr ⟨s, hs, rfl⟩, Finset.mem_union_left _ hsx⟩
  · rintro ⟨b, hb, hbx⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_union.mp hbx with hx | hx
    · exact (hu.2.2.2.1 x).mpr ⟨s, hs, hx⟩
    · exact (hu.2.2.2.1 x).mpr ⟨mirrorPiece s, mirrorPiece_mem hf hs, hx⟩

theorem orbitBlocks_disjoint {n : ℕ} {u : Finset (Finset (Fin 3 → ℤ))}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u)
    {a b : Finset (Fin 3 → ℤ)} (ha : a ∈ u.image orbitBlock) (hb : b ∈ u.image orbitBlock)
    (hne : a ≠ b) : Disjoint a b := by
  refine Finset.disjoint_left.mpr ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  intro x hx hy
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact hne (congrArg orbitBlock (hu.2.2.2.2 s hs t ht x hx hy))
    · exact hne ((congrArg orbitBlock (hu.2.2.2.2 s hs (mirrorPiece t)
        (mirrorPiece_mem hf ht) x hx hy)).trans (orbitBlock_mirror t))
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact hne ((orbitBlock_mirror s).symm.trans (congrArg orbitBlock
        (hu.2.2.2.2 (mirrorPiece s) (mirrorPiece_mem hf hs) t ht x hx hy)))
    · exact hne (congrArg orbitBlock (mirrorPiece_involutive.injective
        (hu.2.2.2.2 (mirrorPiece s) (mirrorPiece_mem hf hs)
          (mirrorPiece t) (mirrorPiece_mem hf ht) x hx hy)))

theorem tiling_gives_reflection_quotient {n : ℕ} {u : Finset (Finset (Fin 3 → ℤ))}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u) :
    (∀ x, ferudunCell n x → ∃ b ∈ u.image orbitBlock, halfRep x ∈ b.image halfRep) ∧
    (∀ a ∈ u.image orbitBlock, ∀ b ∈ u.image orbitBlock, a ≠ b →
      Disjoint (a.image halfRep) (b.image halfRep)) := by
  constructor
  · intro x hx
    obtain ⟨b, hb, hbx⟩ := (orbitBlocks_cover hu hf x).mp hx
    exact ⟨b, hb, Finset.mem_image.mpr ⟨x, hbx, rfl⟩⟩
  · intro a ha b hb hne
    have fixedA : mirrorPiece a = a := by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
      exact orbitBlock_fixed s
    have fixedB : mirrorPiece b = b := by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
      exact orbitBlock_fixed s
    exact (halfRep_image_disjoint_iff fixedA fixedB).mpr (orbitBlocks_disjoint hu hf ha hb hne)

end FerudunReflection

#print axioms FerudunReflection.pair_or_fixed
#print axioms FerudunReflection.tiling_gives_reflection_quotient
