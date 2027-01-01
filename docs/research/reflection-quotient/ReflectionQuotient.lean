import Reflection
import Mathlib.Tactic

namespace FerudunReflection

theorem mirrorCell_involutive : Function.Involutive mirrorCell := by
  intro x
  funext i
  simp [mirrorCell]

theorem mirror_preserves_adjacency {x y : Fin 3 → ℤ} (h : ferudunAdjacent x y) :
    ferudunAdjacent (mirrorCell x) (mirrorCell y) := by
  simpa [ferudunAdjacent, add_comm (a := (x 1 - y 1)^2)] using h

theorem no_strict_crossing {n : ℕ} {x y : Fin 3 → ℤ}
    (hx : ferudunCell n x) (hy : ferudunCell n y)
    (hxy : ferudunAdjacent x y)
    (hpos : x 0 < x 1) (hneg : y 1 < y 0) : False := by
  obtain ⟨_, r, _, hr⟩ := hx
  obtain ⟨_, r', _, hr'⟩ := hy
  have hxres : x 0 % 3 = x 1 % 3 := (hr 0).2.trans (hr 1).2.symm
  have hyres : y 0 % 3 = y 1 % 3 := (hr' 0).2.trans (hr' 1).2.symm
  have xgap : 3 ≤ x 1 - x 0 := by omega
  have ygap : 3 ≤ y 0 - y 1 := by omega
  have hadj : (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2 = 6 := hxy
  have lower : -3 < x 0 - y 0 := by
    by_contra! h
    have hproduct : 0 ≤ (3 - (x 0 - y 0)) * (-(x 0 - y 0) - 3) := by
      exact mul_nonneg (by omega) (by omega)
    nlinarith only [hproduct, hadj, sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  have upper : x 1 - y 1 < 3 := by
    by_contra! h
    have hproduct : 0 ≤ (x 1 - y 1 + 3) * (x 1 - y 1 - 3) := by
      exact mul_nonneg (by omega) (by omega)
    nlinarith only [hproduct, hadj, sq_nonneg (x 0 - y 0), sq_nonneg (x 2 - y 2)]
  omega

theorem adjacent_symm {x y : Fin 3 → ℤ} (h : ferudunAdjacent x y) :
    ferudunAdjacent y x := by
  unfold ferudunAdjacent at *
  linear_combination h

def halfRep (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  if x 0 ≤ x 1 then x else mirrorCell x

theorem halfRep_preserves_adjacency {n : ℕ} {x y : Fin 3 → ℤ}
    (hx : ferudunCell n x) (hy : ferudunCell n y) (hxy : ferudunAdjacent x y) :
    ferudunAdjacent (halfRep x) (halfRep y) := by
  unfold halfRep
  split
  · rename_i hxle
    split
    · exact hxy
    · rename_i hynle
      have hxeq : x 0 = x 1 := by
        by_contra h
        exact no_strict_crossing hx hy hxy (lt_of_le_of_ne hxle h) (lt_of_not_ge hynle)
      rw [← (mirrorCell_eq_self_iff x).mpr hxeq]
      exact mirror_preserves_adjacency hxy
  · rename_i hxnle
    split
    · rename_i hyle
      have hyeq : y 0 = y 1 := by
        by_contra h
        exact no_strict_crossing hy hx (adjacent_symm hxy)
          (lt_of_le_of_ne hyle h) (lt_of_not_ge hxnle)
      rw [← (mirrorCell_eq_self_iff y).mpr hyeq]
      exact mirror_preserves_adjacency hxy
    · exact mirror_preserves_adjacency hxy

theorem halfRep_image_connected {n : ℕ} {s : Finset (Fin 3 → ℤ)}
    (connected : ferudunConnected s) (hboard : ∀ x ∈ s, ferudunCell n x) :
    ferudunConnected (s.image halfRep) := by
  constructor
  · exact connected.1.image _
  · intro t ht htNonempty htProper
    let pre := s.filter (fun x => halfRep x ∈ t)
    have hpre : pre ⊆ s := Finset.filter_subset _ _
    have hnonempty : pre.Nonempty := by
      obtain ⟨v, hv⟩ := htNonempty
      obtain ⟨x, hx, hrv⟩ := Finset.mem_image.mp (ht hv)
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hrv ▸ hv⟩⟩
    have hproper : pre ≠ s := by
      intro heq
      apply htProper
      refine Finset.Subset.antisymm ht ?_
      intro v hv
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv
      have hmem : x ∈ pre := heq ▸ hx
      exact hxv ▸ (Finset.mem_filter.mp hmem).2
    obtain ⟨x, hx, y, hy, hny, hxy⟩ := connected.2 pre hpre hnonempty hproper
    have hx' := Finset.mem_filter.mp hx
    refine ⟨halfRep x, hx'.2, halfRep y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      fun h => hny (Finset.mem_filter.mpr ⟨hy, h⟩), ?_⟩
    exact halfRep_preserves_adjacency (hboard _ hx'.1) (hboard _ hy) hxy

end FerudunReflection

#print axioms FerudunReflection.no_strict_crossing
#print axioms FerudunReflection.halfRep_image_connected
