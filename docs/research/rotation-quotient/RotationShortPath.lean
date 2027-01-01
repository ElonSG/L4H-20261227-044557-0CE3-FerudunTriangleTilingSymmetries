import RotationPieceCount
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace FerudunRotation

theorem short_path_on_equal_keys
    {V K : Type} [DecidableEq V] [DecidableEq K] (G : SimpleGraph V)
    (keys : V → K) (ks : Finset K) (hk : ∀ x, keys x ∈ ks)
    (existsPath : ∃ a b, a ≠ b ∧ keys a = keys b ∧ G.Reachable a b) :
    ∃ a b, a ≠ b ∧ keys a = keys b ∧ ∃ p : G.Walk a b, p.length ≤ ks.card := by
  classical
  let hasLength (n : ℕ) : Prop :=
    ∃ a b, a ≠ b ∧ keys a = keys b ∧ ∃ p : G.Walk a b, p.IsPath ∧ p.length = n
  have hex : ∃ n, hasLength n := by
    obtain ⟨a,b,hab,hkeys,⟨p⟩⟩ := existsPath
    exact ⟨(p.toPath : G.Walk a b).length, a, b, hab, hkeys, p.toPath, p.toPath.property, rfl⟩
  obtain ⟨a,b,hab,hkeys,p,hpath,hlen⟩ := Nat.find_spec hex
  have short {i j : ℕ} (hij : i < j) (hj : j < p.length)
      (he : keys (p.getVert i) = keys (p.getVert j)) : False := by
    let q := (p.drop i).take (j - i)
    have hterm : (p.drop i).getVert (j-i) = p.getVert j := by
      rw [SimpleGraph.Walk.drop_getVert, show i + (j-i) = j by omega]
    have hqpath : q.IsPath := (hpath.drop i).take (j-i)
    let r := q.copy rfl hterm
    have hrpath : r.IsPath := by
      rw [SimpleGraph.Walk.isPath_copy]
      exact hqpath
    have hrlen : r.length = j-i := by
      simp only [r, q, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
        SimpleGraph.Walk.drop_length]
      omega
    have hne : p.getVert i ≠ p.getVert j := by
      intro heq
      have hi : i ∈ {k | k ≤ p.length} := by simp; omega
      have hj' : j ∈ {k | k ≤ p.length} := by simp; omega
      exact hij.ne (hpath.getVert_injOn hi hj' heq)
    have found : hasLength (j-i) := ⟨_, _, hne, he, r, hrpath, hrlen⟩
    have hd := Nat.find_min' hex found
    omega
  let mapKey : ℕ → K := fun i => keys (p.getVert i)
  have hinj : Set.InjOn mapKey ↑(Finset.range p.length) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (short h hj' he).elim
    · exact h
    · exact (short h hi' he.symm).elim
  have hsub : (Finset.range p.length).image mapKey ⊆ ks := by
    intro k hk'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk'
    exact hk (p.getVert i)
  refine ⟨a,b,hab,hkeys,p,?_⟩
  have hbound := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hbound

def pieceGraph (s : Piece) : SimpleGraph {x : Cell // x ∈ s} where
  Adj a b := ferudunAdjacent a.val b.val
  symm := ⟨by
    intro a b h
    unfold ferudunAdjacent at *
    linear_combination h⟩
  loopless := ⟨by
    intro a ha
    unfold ferudunAdjacent at ha
    simp at ha⟩

theorem pieceGraph_reachable {s : Piece} (hs : ferudunConnected s)
    (x y : {z : Cell // z ∈ s}) : (pieceGraph s).Reachable x y := by
  classical
  let reached := s.filter fun z => ∃ hz : z ∈ s, (pieceGraph s).Reachable x ⟨z,hz⟩
  have hsub : reached ⊆ s := Finset.filter_subset _ _
  have xmem : x.val ∈ reached := Finset.mem_filter.mpr ⟨x.property, x.property, SimpleGraph.Reachable.refl _⟩
  have hall : reached = s := by
    by_contra! hne
    obtain ⟨a, ha, b, hb, hnb, hab⟩ := hs.2 reached hsub ⟨x.val, xmem⟩ hne
    obtain ⟨_, ha', hwalk⟩ := Finset.mem_filter.mp ha
    have hstep : (pieceGraph s).Adj ⟨a,ha'⟩ ⟨b,hb⟩ := hab
    exact hnb (Finset.mem_filter.mpr ⟨hb, hb, hwalk.trans hstep.reachable⟩)
  have hy : y.val ∈ reached := hall.symm ▸ y.property
  obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hy
  exact hr

theorem turn_invariant_piece_has_short_path
    {n : ℕ} {s : Piece} (hn : 3 ∣ n) (hboard : ∀ x ∈ s, ferudunCell n x)
    (hc : ferudunConnected s) (hf : turnPiece s = s) :
    ∃ x y : {z : Cell // z ∈ s}, x ≠ y ∧ cellKey x.val = cellKey y.val ∧
      ∃ p : (pieceGraph s).Walk x y, p.length ≤ (s.image cellKey).card := by
  apply short_path_on_equal_keys (pieceGraph s) (fun x => cellKey x.val) (s.image cellKey)
  · intro x
    exact Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩
  · obtain ⟨a, ha⟩ := hc.1
    have hb : turnCell a ∈ s := hf ▸ Finset.mem_image.mpr ⟨a, ha, rfl⟩
    refine ⟨⟨a,ha⟩, ⟨turnCell a,hb⟩, ?_, (cycleOrbit_rotate turnCell_thrice a).symm,
      pieceGraph_reachable hc _ _⟩
    exact fun he => no_fixed_center_of_multiple_three hn (hboard a ha) (congrArg Subtype.val he).symm

end FerudunRotation

#print axioms FerudunRotation.short_path_on_equal_keys
#print axioms FerudunRotation.turn_invariant_piece_has_short_path
