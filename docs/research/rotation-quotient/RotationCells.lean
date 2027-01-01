import Target
import Mathlib.Tactic

namespace FerudunRotation

abbrev Cell := Fin 3 → ℤ
abbrev Piece := Finset Cell
abbrev Tiling := Finset Piece

def turnPerm : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)

def turnCell (x : Cell) : Cell := fun i => x (turnPerm i)

def turnPiece (s : Piece) : Piece := s.image turnCell

@[simp] theorem turnCell_zero (x : Cell) : turnCell x 0 = x 1 :=
  congrArg x (by decide +kernel : turnPerm 0 = 1)

@[simp] theorem turnCell_one (x : Cell) : turnCell x 1 = x 2 :=
  congrArg x (by decide +kernel : turnPerm 1 = 2)

@[simp] theorem turnCell_two (x : Cell) : turnCell x 2 = x 0 :=
  congrArg x (by decide +kernel : turnPerm 2 = 0)

theorem turnCell_thrice (x : Cell) : turnCell (turnCell (turnCell x)) = x := by
  funext i
  fin_cases i <;> simp

theorem turnCell_preserves_board {n : ℕ} {x : Cell} :
    ferudunCell n x ↔ ferudunCell n (turnCell x) := by
  have fwd (y : Cell) (h : ferudunCell n y) : ferudunCell n (turnCell y) := by
    obtain ⟨hs, r, hr, hall⟩ := h
    refine ⟨?_, r, hr, ?_⟩
    · simp only [turnCell_zero, turnCell_one, turnCell_two]
      omega
    · intro i
      exact hall (turnPerm i)
  exact ⟨fwd x, fun h => turnCell_thrice x ▸ fwd _ (fwd _ h)⟩

theorem no_fixed_center_of_multiple_three {n : ℕ} (hn : 3 ∣ n) {x : Cell}
    (hx : ferudunCell n x) : turnCell x ≠ x := by
  intro he
  have h₁ : x 1 = x 0 := by
    simpa only [turnCell_zero] using congrFun he 0
  have h₂ : x 2 = x 1 := by
    simpa only [turnCell_one] using congrFun he 1
  obtain ⟨hs, r, hr, h⟩ := hx
  have x0 : x 0 = n := by omega
  have residue := (h 0).2
  obtain ⟨k, hk⟩ := hn
  rcases hr with (rfl | rfl) <;> omega

def cycleOrbit {α : Type} [DecidableEq α] (f : α → α) (x : α) : Finset α :=
  {x, f x, f (f x)}

theorem cycleOrbit_mem {α : Type} [DecidableEq α] {f : α → α} {x y : α} :
    y ∈ cycleOrbit f x ↔ y = x ∨ y = f x ∨ y = f (f x) := by
  simp [cycleOrbit]

theorem cycleOrbit_rotate {α : Type} [DecidableEq α] {f : α → α}
    (h3 : ∀ x, f (f (f x)) = x) (x : α) : cycleOrbit f (f x) = cycleOrbit f x := by
  ext y
  simp only [cycleOrbit_mem, h3]
  tauto

theorem cycleOrbit_eq_iff {α : Type} [DecidableEq α] {f : α → α}
    (h3 : ∀ x, f (f (f x)) = x) {x y : α} :
    cycleOrbit f x = cycleOrbit f y ↔ x ∈ cycleOrbit f y := by
  constructor
  · intro h
    rw [← h]
    exact cycleOrbit_mem.mpr (Or.inl rfl)
  · intro h
    rcases cycleOrbit_mem.mp h with h | h | h
    · rw [h]
    · rw [h, cycleOrbit_rotate h3]
    · rw [h, cycleOrbit_rotate h3, cycleOrbit_rotate h3]

theorem cycleOrbit_has_three {α : Type} [DecidableEq α] {f : α → α}
    (h3 : ∀ x, f (f (f x)) = x) {x : α} (hx : f x ≠ x) :
    (cycleOrbit f x).card = 3 := by
  have hxx : x ≠ f (f x) := by
    intro h
    exact hx ((congrArg f h).trans (h3 x))
  have hxy : f x ≠ f (f x) := by
    intro h
    have h' := congrArg f h
    rw [h3] at h'
    exact hxx h'.symm
  simp [cycleOrbit, hx.symm, hxx, hxy]

def cellKey (x : Cell) : Piece := cycleOrbit turnCell x

theorem cellKey_size_of_multiple_three {n : ℕ} (hn : 3 ∣ n) {x : Cell}
    (hx : ferudunCell n x) : (cellKey x).card = 3 :=
  cycleOrbit_has_three turnCell_thrice (no_fixed_center_of_multiple_three hn hx)

end FerudunRotation

#print axioms FerudunRotation.cellKey_size_of_multiple_three
