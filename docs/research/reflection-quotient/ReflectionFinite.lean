import ReflectionOrbits
import Mathlib.Tactic

namespace FerudunReflection

abbrev Cell := Fin 3 → ℤ
abbrev Piece := Finset Cell

def coord (n : ℕ) (a b : ℕ) : Cell :=
  ![(a : ℤ), (b : ℤ), 3 * (n : ℤ) - (a : ℤ) - (b : ℤ)]

def boardCondition (x : Cell) : Prop :=
  0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧
    (x 0 % 3 = 1 ∨ x 0 % 3 = 2) ∧ x 1 % 3 = x 0 % 3 ∧ x 2 % 3 = x 0 % 3

instance (x : Cell) : Decidable (boardCondition x) := by
  unfold boardCondition
  infer_instance

def halfBoard (n : ℕ) : Finset Cell :=
  (((Finset.range (3*n)).product (Finset.range (3*n))).image
    (fun ab => coord n ab.1 ab.2)).filter fun x => boardCondition x ∧ x 0 ≤ x 1

theorem halfBoard_mem {n : ℕ} {x : Cell} :
    x ∈ halfBoard n ↔ ferudunCell n x ∧ x 0 ≤ x 1 := by
  rw [halfBoard, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨a,b⟩, _, rfl⟩, ⟨⟨ha, hb, hc, hr, hb', hc'⟩, hle⟩⟩
    refine ⟨⟨?_, coord n a b 0 % 3, hr, ?_⟩, hle⟩
    · simp [coord]
    · intro i
      fin_cases i
      · exact ⟨ha, rfl⟩
      · exact ⟨hb, hb'⟩
      · exact ⟨hc, hc'⟩
  · rintro ⟨⟨hsum, r, hr, h⟩, hle⟩
    have ha := (h 0).1
    have hb := (h 1).1
    have hc := (h 2).1
    refine ⟨⟨(x 0 |>.toNat, x 1 |>.toNat), ?_, ?_⟩, ?_⟩
    · change _ ∈ Finset.range (3*n) ×ˢ Finset.range (3*n)
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · funext i
      fin_cases i <;> simp [coord] <;> omega
    · exact ⟨⟨ha, hb, hc, (h 0).2 ▸ hr, (h 1).2.trans (h 0).2.symm,
        (h 2).2.trans (h 0).2.symm⟩, hle⟩

def cellWeight (x : Cell) : ℕ :=
  if x 0 = x 1 then 1 else 2

def shapeWeight (s : Piece) : ℕ := ∑ x ∈ s, cellWeight x

def canAdd (n : ℕ) (s : Piece) (x : Cell) : Prop :=
  x ∉ s ∧ (∃ y ∈ s, ferudunAdjacent y x) ∧ shapeWeight (insert x s) ≤ n

instance (x y : Cell) : Decidable (ferudunAdjacent x y) := by
  unfold ferudunAdjacent
  infer_instance

instance (n : ℕ) (s : Piece) (x : Cell) : Decidable (canAdd n s x) := by
  unfold canAdd
  infer_instance

def expand (board : Finset Cell) (bound : ℕ) (s : Piece) : Finset Piece :=
  insert s ((board.filter (canAdd bound s)).image (fun x => insert x s))

def candidates (board : Finset Cell) (bound : ℕ) (initial : Piece) : ℕ → Finset Piece
  | 0 => {initial}
  | fuel + 1 => (candidates board bound initial fuel).biUnion (expand board bound)

theorem candidates_succ_preserves {board : Finset Cell} {bound : ℕ} {initial s : Piece}
    {k : ℕ} (h : s ∈ candidates board bound initial k) :
    s ∈ candidates board bound initial (k + 1) := by
  exact Finset.mem_biUnion.mpr ⟨s, h, Finset.mem_insert_self _ _⟩

theorem candidates_mono {board : Finset Cell} {bound : ℕ} {initial s : Piece}
    {k j : ℕ} (hle : k ≤ j) (h : s ∈ candidates board bound initial k) :
    s ∈ candidates board bound initial j := by
  induction j, hle using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact candidates_succ_preserves ih

theorem candidates_step {board : Finset Cell} {bound : ℕ} {initial s : Piece}
    {x : Cell} {k : ℕ} (hs : s ∈ candidates board bound initial k)
    (hx : x ∈ board) (hadd : canAdd bound s x) :
    insert x s ∈ candidates board bound initial (k + 1) := by
  refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_insert_of_mem ?_⟩
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hadd⟩, rfl⟩

theorem candidates_complete
    {board : Finset Cell} {bound : ℕ} {initial final : Piece} {fuel : ℕ}
    (hboard : final ⊆ board)
    (hconnected : ferudunConnected final)
    (hbound : shapeWeight final ≤ bound)
    (hsub : initial ⊆ final) (hne : initial.Nonempty)
    (hfuel : final.card ≤ initial.card + fuel) :
    final ∈ candidates board bound initial fuel := by
  have extend (current : Piece) (k : ℕ) (hr : current ∈ candidates board bound initial k)
      (hp : current ⊆ final) (hn : current.Nonempty)
      (hcard : final.card ≤ current.card + (fuel - k)) (hk : k ≤ fuel) :
      final ∈ candidates board bound initial fuel := by
    induction hrem : fuel - k using Nat.strong_induction_on generalizing current k with
    | h rem ih =>
      by_cases done : current = final
      · exact candidates_mono hk (done ▸ hr)
      · have hlt : current.card < final.card :=
          Finset.card_lt_card (ssubset_of_subset_of_ne hp done)
        obtain ⟨x, hx, y, hy, hny, hxy⟩ := hconnected.2 current hp hn done
        have hsub' : insert y current ⊆ final := Finset.insert_subset hy hp
        have hsum : shapeWeight (insert y current) ≤ bound := by
          exact le_trans (Finset.sum_le_sum_of_subset hsub') hbound
        have hstep := candidates_step hr (hboard hy) ⟨hny, ⟨x, hx, hxy⟩, hsum⟩
        have hcard' : (insert y current).card = current.card + 1 :=
          Finset.card_insert_of_notMem hny
        exact ih (fuel - (k+1)) (by omega) (insert y current) (k+1) hstep hsub'
          ⟨y, Finset.mem_insert_self _ _⟩ (by omega) (by omega) rfl
  exact extend initial 0 (by simp [candidates]) hsub hne (by simpa using hfuel) (by omega)

end FerudunReflection

#print axioms FerudunReflection.halfBoard_mem
#print axioms FerudunReflection.candidates_complete
