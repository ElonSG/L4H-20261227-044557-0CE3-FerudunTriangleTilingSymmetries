import RotationNeighbor

namespace FerudunRotation

theorem neighbor_step_bound {n : ℕ} {x y : Cell} (hx : ferudunCell n x) (hy : ferudunCell n y)
    (ha : ferudunAdjacent x y) (i : Fin 3) : -2 ≤ y i - x i ∧ y i - x i ≤ 2 := by
  have hs := adjacent_step hx hy ha
  simp only [cellSteps, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h | h | h | h | h | h <;>
    have hval := congrFun h i
  all_goals
    change y i - x i = _ at hval
    rw [hval]
    fin_cases i <;> decide +kernel

theorem bounded_walk_displacement {n : ℕ} {s : Piece}
    (hboard : ∀ x ∈ s, ferudunCell n x)
    {x y : {z : Cell // z ∈ s}} (p : (pieceGraph s).Walk x y) (i : Fin 3) :
    -(2 * (p.length : ℤ)) ≤ y.val i - x.val i ∧ y.val i - x.val i ≤ 2 * (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hstep := neighbor_step_bound (hboard a.val a.property) (hboard b.val b.property) h i
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

def nearStarts : Piece :=
  {![8,14,14], ![14,14,8], ![14,8,14],
   ![10,10,16], ![10,16,10], ![16,10,10],
   ![11,11,14], ![11,14,11], ![14,11,11]}

theorem starts_complete {x : Cell}
    (hs : ferudunCell 12 x) (hno : x ∉ centralOrbit)
    (h01 : -8 ≤ x 0 - x 1 ∧ x 0 - x 1 ≤ 8)
    (h12 : -8 ≤ x 1 - x 2 ∧ x 1 - x 2 ≤ 8)
    (h20 : -8 ≤ x 2 - x 0 ∧ x 2 - x 0 ≤ 8) :
    x ∈ nearStarts := by
  let a := x 0
  let b := x 1
  let c := x 2
  have hx : x = ![a,b,c] := by
    funext i
    fin_cases i <;> rfl
  have hsum : a + b + c = 36 := hs.1
  have h₀ : 7 ≤ a ∧ a ≤ 17 := by simp only [a,b,c] at *; omega
  have h₁ : 7 ≤ b ∧ b ≤ 17 := by simp only [a,b,c] at *; omega
  obtain ⟨r,hr,hrem⟩ := hs.2
  have ha : a % 3 = r := (hrem 0).2
  have hb : b % 3 = r := (hrem 1).2
  have hc : c % 3 = r := (hrem 2).2
  change -8 ≤ a - b ∧ a - b ≤ 8 at h01
  change -8 ≤ b - c ∧ b - c ≤ 8 at h12
  change -8 ≤ c - a ∧ c - a ≤ 8 at h20
  rw [hx] at hno ⊢
  obtain ⟨hal,hau⟩ := h₀
  obtain ⟨hbl,hbu⟩ := h₁
  have heq : c = 36 - a - b := by omega
  rw [heq] at hno ⊢
  interval_cases a <;> interval_cases b <;> try omega
  all_goals
    first | decide +kernel | exact (hno (by decide +kernel)).elim

@[irreducible] def nearFour (x y : Cell) : Prop := y ∈ nearbyOutside x 4

theorem nearStarts_no_short_turn {x : Cell} (hx : x ∈ nearStarts) :
    ¬nearFour x (turnCell x) ∧ ¬nearFour x (turnCell (turnCell x)) := by
  unfold nearFour
  simp only [nearStarts, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> decide +kernel

theorem short_exterior_turn_impossible {s : Piece}
    (hboard : ∀ x ∈ s, ferudunCell 12 x) (hno : ∀ x ∈ s, x ∉ centralOrbit)
    {x y : {z : Cell // z ∈ s}} (hxy : x ≠ y) (hkey : cellKey x.val = cellKey y.val)
    (p : (pieceGraph s).Walk x y) (hlen : p.length ≤ 4) : False := by
  have near : nearFour x.val y.val := by
    unfold nearFour
    exact @walk_nearby_outside s hboard hno x y p 4 hlen
  have within (i : Fin 3) : -8 ≤ y.val i - x.val i ∧ y.val i - x.val i ≤ 8 := by
    have hd := bounded_walk_displacement hboard p i
    omega
  have h0 := within 0
  have h1 := within 1
  have h2 := within 2
  have hturns := cycleOrbit_mem.mp ((cycleOrbit_eq_iff turnCell_thrice).mp hkey.symm)
  have hext : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
  rcases hturns with heq | heq | heq
  · exact hext heq.symm
  · have begins : x.val ∈ nearStarts := by
      rw [congrFun heq 0] at h0
      rw [congrFun heq 1] at h1
      rw [congrFun heq 2] at h2
      simp only [turnCell_zero, turnCell_one, turnCell_two] at h0 h1 h2
      exact starts_complete (hboard x.val x.property) (hno x.val x.property)
        (by omega) (by omega) (by omega)
    exact (nearStarts_no_short_turn begins).1 (heq ▸ near)
  · have begins : x.val ∈ nearStarts := by
      rw [congrFun heq 0] at h0
      rw [congrFun heq 1] at h1
      rw [congrFun heq 2] at h2
      simp only [turnCell_zero, turnCell_one, turnCell_two] at h0 h1 h2
      exact starts_complete (hboard x.val x.property) (hno x.val x.property)
        (by omega) (by omega) (by omega)
    exact (nearStarts_no_short_turn begins).2 (heq ▸ near)

end FerudunRotation

#print axioms FerudunRotation.short_exterior_turn_impossible
