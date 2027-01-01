import RotationKeyCard

namespace FerudunRotation

def displacement (a b c : ℤ) : Cell := ![a,b,c]

def cellSteps : Finset Cell :=
  {displacement 1 1 (-2), displacement 1 (-2) 1, displacement (-2) 1 1,
    displacement (-1) (-1) 2, displacement (-1) 2 (-1), displacement 2 (-1) (-1)}
theorem adjacent_step {n : ℕ} {x y : Cell}
    (hx : ferudunCell n x) (hy : ferudunCell n y)
    (hxy : ferudunAdjacent x y) : (fun i => y i - x i) ∈ cellSteps := by
  let a := y 0 - x 0
  let b := y 1 - x 1
  let c := y 2 - x 2
  have hfun : (fun i => y i - x i) = ![a,b,c] := by
    funext i
    fin_cases i <;> rfl
  have hsum : a + b + c = 0 := by
    have hxsum := hx.1
    have hysum := hy.1
    dsimp [a,b,c]
    omega
  have hn : a^2 + b^2 + c^2 = 6 := by
    dsimp [a,b,c]
    unfold ferudunAdjacent at hxy
    linear_combination hxy
  have bound (u v w : ℤ) (h : u^2 + v^2 + w^2 = 6) : -2 ≤ u ∧ u ≤ 2 := by
    constructor
    · by_contra! he
      have hp : 0 ≤ (-u-3)*(-u+3) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp, sq_nonneg v, sq_nonneg w, h]
    · by_contra! he
      have hp : 0 ≤ (u-3)*(u+3) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp, sq_nonneg v, sq_nonneg w, h]
  obtain ⟨ba₁, ba₂⟩ := bound a b c hn
  obtain ⟨bb₁, bb₂⟩ := bound b a c (by linear_combination hn)
  obtain ⟨bc₁, bc₂⟩ := bound c b a (by linear_combination hn)
  rw [hfun]
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num at hn
  all_goals first | omega | decide +kernel

def boardCondition (n : ℕ) (x : Cell) : Prop :=
  x 0 + x 1 + x 2 = 3 * (n : ℤ) ∧
  0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧
  (x 0 % 3 = 1 ∨ x 0 % 3 = 2) ∧ x 1 % 3 = x 0 % 3 ∧ x 2 % 3 = x 0 % 3

instance (n : ℕ) (x : Cell) : Decidable (boardCondition n x) := by
  unfold boardCondition
  infer_instance

theorem boardCondition_of_cell {n : ℕ} {x : Cell} (hx : ferudunCell n x) :
    boardCondition n x := by
  obtain ⟨hs,r,hr,h⟩ := hx
  exact ⟨hs, (h 0).1, (h 1).1, (h 2).1, (h 0).2 ▸ hr,
    (h 1).2.trans (h 0).2.symm, (h 2).2.trans (h 0).2.symm⟩

def centralOrbit : Piece := cellKey (![10,13,13] : Cell)

def outsideCenter (x : Cell) : Prop := boardCondition 12 x ∧ x ∉ centralOrbit

instance (x : Cell) : Decidable (outsideCenter x) := by
  unfold outsideCenter
  infer_instance

def neighborsOutside (x : Cell) : Piece :=
  (cellSteps.image (fun d => fun i => x i + d i)).filter outsideCenter

theorem neighboringOutside {x y : Cell} (hx : ferudunCell 12 x) (hy : ferudunCell 12 y)
    (hno : y ∉ centralOrbit) (ha : ferudunAdjacent x y) : y ∈ neighborsOutside x := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i => y i - x i,
    adjacent_step hx hy ha, ?_⟩, ⟨boardCondition_of_cell hy,hno⟩⟩
  funext i
  dsimp
  omega

def nearbyOutside (x : Cell) : ℕ → Piece
  | 0 => {x}
  | k+1 => insert x ((neighborsOutside x).biUnion fun y => nearbyOutside y k)

theorem walk_nearby_outside {s : Piece}
    (hboard : ∀ x ∈ s, ferudunCell 12 x) (hno : ∀ x ∈ s, x ∉ centralOrbit)
    {x y : {z : Cell // z ∈ s}} (p : (pieceGraph s).Walk x y) {k : ℕ}
    (hk : p.length ≤ k) : y.val ∈ nearbyOutside x.val k := by
  induction p generalizing k with
  | nil =>
    cases k with
    | zero => exact Finset.mem_singleton_self _
    | succ k => exact Finset.mem_insert_self _ _
  | @cons a b c h p ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      apply Finset.mem_insert_of_mem
      have hb : b.val ∈ neighborsOutside a.val :=
        neighboringOutside (hboard _ a.property) (hboard _ b.property) (hno _ b.property) h
      have hlen : p.length ≤ k := by simpa using hk
      change c.val ∈ (neighborsOutside a.val).biUnion (fun z => nearbyOutside z k)
      rw [Finset.mem_biUnion]
      refine ⟨b.val, hb, ?_⟩
      exact ih hlen

end FerudunRotation

#print axioms FerudunRotation.walk_nearby_outside
