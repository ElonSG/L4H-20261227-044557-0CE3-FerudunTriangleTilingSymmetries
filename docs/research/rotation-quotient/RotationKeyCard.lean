import RotationShortPath

namespace FerudunRotation

theorem key_fiber_eq {s : Piece} (ht : turnPiece s = s)
    {v : Piece} (hv : v ∈ s.image cellKey) :
    s.filter (fun x => cellKey x = v) = v := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  ext y
  rw [Finset.mem_filter]
  unfold cellKey
  rw [cycleOrbit_eq_iff turnCell_thrice]
  constructor
  · exact And.right
  · intro hy
    have next {z : Cell} (hz : z ∈ s) : turnCell z ∈ s :=
      ht ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩
    refine ⟨?_,hy⟩
    rcases cycleOrbit_mem.mp hy with (rfl | rfl | rfl)
    · exact hx
    · exact next hx
    · exact next (next hx)

theorem cardinal_key_image_for_turn_invariant
    {n : ℕ} {s : Piece} (hn : 3 ∣ n) (hboard : ∀ x ∈ s, ferudunCell n x)
    (ht : turnPiece s = s) :
    s.card = 3 * (s.image cellKey).card := by
  have hf (v : Piece) (hv : v ∈ s.image cellKey) :
      (s.filter fun x => cellKey x = v).card = 3 := by
    rw [key_fiber_eq ht hv]
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact cellKey_size_of_multiple_three hn (hboard x hx)
  calc
    s.card = ∑ v ∈ s.image cellKey, (s.filter fun x => cellKey x = v).card :=
      Finset.card_eq_sum_card_image cellKey s
    _ = 3 * (s.image cellKey).card := by
      rw [Finset.sum_congr rfl hf]
      simp [Nat.mul_comm]

theorem twelve_turn_invariant_implies_short_path {s : Piece}
    (hboard : ∀ x ∈ s, ferudunCell 12 x)
    (hc : ferudunConnected s) (hsize : s.card = 12) (ht : turnPiece s = s) :
    ∃ x y : {z : Cell // z ∈ s}, x ≠ y ∧ cellKey x.val = cellKey y.val ∧
      ∃ p : (pieceGraph s).Walk x y, p.length ≤ 4 := by
  have hn : 3 ∣ (12 : ℕ) := by decide +kernel
  have hcard := cardinal_key_image_for_turn_invariant hn hboard ht
  obtain ⟨x,y,hxy,hk,p,hp⟩ := turn_invariant_piece_has_short_path hn hboard hc ht
  exact ⟨x,y,hxy,hk,p,by omega⟩

end FerudunRotation

#print axioms FerudunRotation.twelve_turn_invariant_implies_short_path
