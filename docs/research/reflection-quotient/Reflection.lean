import Target
import Mathlib.Tactic

namespace FerudunReflection

def mirrorCell (x : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => x (Equiv.swap 0 1 i)

def mirrorPiece (s : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℤ) :=
  s.image mirrorCell

@[simp] theorem mirrorCell_zero (x : Fin 3 → ℤ) : mirrorCell x 0 = x 1 := by
  simp [mirrorCell]

@[simp] theorem mirrorCell_one (x : Fin 3 → ℤ) : mirrorCell x 1 = x 0 := by
  simp [mirrorCell]

@[simp] theorem mirrorCell_two (x : Fin 3 → ℤ) : mirrorCell x 2 = x 2 := by
  exact congrArg x (by decide +kernel : Equiv.swap (0 : Fin 3) 1 2 = 2)

theorem mirrorCell_eq_self_iff (x : Fin 3 → ℤ) : mirrorCell x = x ↔ x 0 = x 1 := by
  constructor
  · intro h
    have hz := congrFun h 0
    simpa using hz.symm
  · intro h
    funext i
    fin_cases i <;> simp [h]

theorem unique_piece_fixed_of_cell_fixed {n : ℕ}
    {u : Finset (Finset (Fin 3 → ℤ))}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u)
    {s : Finset (Fin 3 → ℤ)} (hs : s ∈ u)
    {x : Fin 3 → ℤ} (hx : x ∈ s) (hm : mirrorCell x = x) :
    mirrorPiece s = s := by
  have hp : mirrorPiece s ∈ u := by
    rw [← hf]
    exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
  have hx' : x ∈ mirrorPiece s := by
    exact Finset.mem_image.mpr ⟨x, hx, hm⟩
  exact hu.2.2.2.2 (mirrorPiece s) hp s hs x hx' hx

def corner (n : ℕ) : Fin 3 → ℤ := ![1, 1, 3 * (n : ℤ) - 2]

theorem corner_is_cell {n : ℕ} (hn : 0 < n) : ferudunCell n (corner n) := by
  unfold ferudunCell corner
  constructor
  · simp
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro i
    fin_cases i <;> simp; omega

theorem invariant_corner {n : ℕ} (hn : 0 < n)
    {u : Finset (Finset (Fin 3 → ℤ))}
    (hu : ferudunTiling n u) (hf : ferudunAct (Equiv.swap 0 1) u = u) :
    ∃ s ∈ u, corner n ∈ s ∧ mirrorPiece s = s := by
  obtain ⟨s, hs, hx⟩ := (hu.2.2.2.1 (corner n)).mp (corner_is_cell hn)
  have hm : mirrorCell (corner n) = corner n := by
    exact (mirrorCell_eq_self_iff (corner n)).mpr rfl
  exact ⟨s, hs, hx, unique_piece_fixed_of_cell_fixed hu hf hs hx hm⟩

theorem no_reflection_of_no_invariant_corner {n : ℕ} (hn : 0 < n)
    (hNo : ∀ s : Finset (Fin 3 → ℤ), s.card = n → ferudunConnected s →
      (∀ x ∈ s, ferudunCell n x) → corner n ∈ s → mirrorPiece s ≠ s)
    {u : Finset (Finset (Fin 3 → ℤ))}
    (hu : ferudunTiling n u) :
    ferudunAct (Equiv.swap 0 1) u ≠ u := by
  intro hf
  obtain ⟨s, hs, hc, hm⟩ := invariant_corner hn hu hf
  exact hNo s (hu.2.1 s hs).1 (hu.2.1 s hs).2
    (fun x hx => (hu.2.2.2.1 x).mpr ⟨s, hs, hx⟩) hc hm

end FerudunReflection

#print axioms FerudunReflection.invariant_corner
#print axioms FerudunReflection.no_reflection_of_no_invariant_corner
