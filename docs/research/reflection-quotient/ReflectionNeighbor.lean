import ReflectionLocalOptions

namespace FerudunReflection

def delta (a b c : ℤ) : Cell := ![a,b,c]

def gridSteps : Finset Cell :=
  {delta 1 1 (-2), delta 1 (-2) 1, delta (-2) 1 1,
    delta (-1) (-1) 2, delta (-1) 2 (-1), delta 2 (-1) (-1)}

theorem adjacent_step {n : ℕ} {x y : Cell}
    (hx : ferudunCell n x) (hy : ferudunCell n y)
    (hxy : ferudunAdjacent x y) : (fun i => y i - x i) ∈ gridSteps := by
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

def halfNeighbors (_n : ℕ) (x : Cell) : Finset Cell :=
  (gridSteps.image fun d => fun i => x i + d i).filter fun y =>
    boardCondition y ∧ y 0 ≤ y 1

theorem halfNeighbor_complete {n : ℕ} {x y : Cell}
    (hx : ferudunCell n x) (hy : ferudunCell n y) (hyle : y 0 ≤ y 1)
    (hxy : ferudunAdjacent x y) : y ∈ halfNeighbors n x := by
  unfold halfNeighbors
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i => y i - x i,
    adjacent_step hx hy hxy, ?_⟩, ?_⟩
  · funext i
    dsimp
    omega
  · obtain ⟨_,r,hr,h⟩ := hy
    exact ⟨⟨(h 0).1, (h 1).1, (h 2).1, (h 0).2 ▸ hr,
      (h 1).2.trans (h 0).2.symm, (h 2).2.trans (h 0).2.symm⟩, hyle⟩

def expandLocal (n : ℕ) (s : Piece) : Finset Piece :=
  insert s (((s.biUnion (halfNeighbors n)).filter (canAdd n s)).image (fun x => insert x s))

def candidatesLocal (n : ℕ) : ℕ → Finset Piece
  | 0 => {{corner n}}
  | steps + 1 => (candidatesLocal n steps).biUnion (expandLocal n)

theorem candidates_le_local {n : ℕ} (hn : 0 < n) (k : ℕ) :
    candidates (halfBoard n) n {corner n} k ⊆ candidatesLocal n k := by
  have inside (j : ℕ) : ∀ s ∈ candidates (halfBoard n) n {corner n} j, s ⊆ halfBoard n := by
    induction j with
    | zero =>
      intro s hs
      rw [candidates, Finset.mem_singleton] at hs
      rw [hs, Finset.singleton_subset_iff, halfBoard_mem]
      exact ⟨corner_is_cell hn, le_rfl⟩
    | succ j ih =>
      intro s hs
      obtain ⟨t, ht, hts⟩ := Finset.mem_biUnion.mp hs
      rcases Finset.mem_insert.mp hts with he | he
      · exact he ▸ ih _ ht
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
        exact Finset.insert_subset (Finset.mem_filter.mp hx).1 (ih _ ht)
  induction k with
  | zero =>
    intro s hs
    exact hs
  | succ k ih =>
    intro s hs
    obtain ⟨t, ht, hts⟩ := Finset.mem_biUnion.mp hs
    refine Finset.mem_biUnion.mpr ⟨t, ih ht, ?_⟩
    rcases Finset.mem_insert.mp hts with he | he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hyBoard, hyAdd⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, hxy⟩ := hyAdd.2.1
      have boardY := halfBoard_mem.mp hyBoard
      have boardX := halfBoard_mem.mp (inside k t ht hx)
      have hy' := halfNeighbor_complete boardX.1 boardY.1 boardY.2 hxy
      refine Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨x, hx, hy'⟩, hyAdd⟩, rfl⟩))

def invariantCornerLocal (n : ℕ) : Finset Piece :=
  (candidatesLocal n (n - 1)).filter fun s => shapeWeight s = n

theorem invariantCorner_le_local {n : ℕ} (hn : 0 < n) :
    invariantCornerCandidates n ⊆ invariantCornerLocal n := by
  intro s hs
  obtain ⟨hc, hw⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨candidates_le_local hn (n - 1) hc, hw⟩

end FerudunReflection

#print axioms FerudunReflection.invariantCorner_le_local
