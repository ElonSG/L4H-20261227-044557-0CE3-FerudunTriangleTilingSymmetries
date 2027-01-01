import Mathlib
import Target

namespace FerudunSymmetry

abbrev Cell := Fin 3 → ℤ
abbrev Perm := Equiv.Perm (Fin 3)

private def reindex (σ : Perm) (x : Cell) : Cell :=
  x ∘ σ

private theorem reindex_injective (σ : Perm) : Function.Injective (reindex σ) := by
  intro x y h
  funext i
  simpa [reindex] using congrFun h (σ.symm i)

private theorem sum_coordinates (σ : Perm) (f : Fin 3 → ℤ) :
    f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := by
  simpa only [Fin.sum_univ_three] using Equiv.sum_comp σ f

private theorem cell_reindex (σ : Perm) (n : ℕ) (x : Cell) :
    ferudunCell n (reindex σ x) ↔ ferudunCell n x := by
  unfold ferudunCell
  change
    (x (σ 0) + x (σ 1) + x (σ 2) = 3 * (n : ℤ) ∧ _) ↔
    (x 0 + x 1 + x 2 = 3 * (n : ℤ) ∧ _)
  rw [sum_coordinates σ x]
  refine and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ => ?_
  exact (σ.surjective.forall (p := fun i => 0 < x i ∧ x i % 3 = r)).symm

private theorem adjacent_reindex (σ : Perm) (x y : Cell) :
    ferudunAdjacent (reindex σ x) (reindex σ y) ↔ ferudunAdjacent x y := by
  unfold ferudunAdjacent
  change
    (x (σ 0) - y (σ 0)) ^ 2 + (x (σ 1) - y (σ 1)) ^ 2 + (x (σ 2) - y (σ 2)) ^ 2 = 6 ↔ _
  rw [sum_coordinates σ (fun i => (x i - y i) ^ 2)]

private theorem reindex_image_injective (σ : Perm) :
    Function.Injective (Finset.image (reindex σ)) := by
  intro s t h
  ext x
  constructor
  · intro hx
    have hm : reindex σ x ∈ t.image (reindex σ) := h ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
    exact reindex_injective σ hyx ▸ hy
  · intro hx
    have hm : reindex σ x ∈ s.image (reindex σ) := h.symm ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
    exact reindex_injective σ hyx ▸ hy

private theorem connected_reindex (σ : Perm) (s : Finset Cell)
    (hs : ferudunConnected s) : ferudunConnected (s.image (reindex σ)) := by
  classical
  refine ⟨hs.1.image _, ?_⟩
  intro t hts ht hneq
  let pre := s.filter fun x => reindex σ x ∈ t
  have hp : pre.image (reindex σ) = t := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hy⟩)
  have hpre : pre.Nonempty := by
    obtain ⟨y, hy⟩ := ht
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp (hp.symm ▸ hy)
    exact ⟨x, hx⟩
  have hproper : pre ≠ s := fun h => hneq (h ▸ hp.symm)
  obtain ⟨x, hx, y, hy, hyn, hxy⟩ := hs.2 pre (Finset.filter_subset _ _) hpre hproper
  exact ⟨reindex σ x, (Finset.mem_filter.mp hx).2, reindex σ y,
    Finset.mem_image_of_mem _ hy, fun h => hyn (Finset.mem_filter.mpr ⟨hy, h⟩),
    (adjacent_reindex σ x y).2 hxy⟩

private theorem congruent_reindex (σ : Perm) (s t : Finset Cell)
    (h : ferudunCongruent s t) :
    ferudunCongruent (s.image (reindex σ)) (t.image (reindex σ)) := by
  obtain ⟨ρ, e, b, he, ht⟩ := h
  refine ⟨(σ.trans ρ).trans σ.symm, e, reindex σ b, he, ?_⟩
  rw [← ht, Finset.image_image, Finset.image_image]
  congr 1
  funext x i
  simp [reindex]

theorem act_tiling (σ : Perm) {n : ℕ} {u : Finset (Finset Cell)}
    (h : ferudunTiling n u) : ferudunTiling n (ferudunAct σ u) := by
  change ferudunTiling n (u.image (Finset.image (reindex σ)))
  obtain ⟨hu, hpieces, hcong, hcover, hdisjoint⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_image_of_injective _ (reindex_image_injective σ)).trans hu
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(Finset.card_image_of_injective _ (reindex_injective σ)).trans (hpieces s hs).1,
      connected_reindex σ s (hpieces s hs).2⟩
  · intro p hp q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    exact congruent_reindex σ s t (hcong s hs t ht)
  · intro y
    let x := reindex σ.symm y
    have hy : reindex σ x = y := by
      funext i
      simp [x, reindex]
    rw [← hy, cell_reindex]
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := (hcover x).1 hx
      exact ⟨s.image (reindex σ), Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hxs⟩
    · rintro ⟨t, ht, hxt⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hxt
      exact (hcover x).2 ⟨s, hs, reindex_injective σ heq ▸ hz⟩
  · intro p hp q hq y hy hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hz
    rw [hdisjoint s hs t ht x hx (reindex_injective σ heq ▸ hz)]

theorem act_compose (σ τ : Perm) (u : Finset (Finset Cell)) :
    ferudunAct σ (ferudunAct τ u) = ferudunAct (σ.trans τ) u := by
  change (u.image (Finset.image (reindex τ))).image (Finset.image (reindex σ)) =
    u.image (Finset.image (reindex (σ.trans τ)))
  rw [Finset.image_image]
  congr 1
  funext s
  rw [Function.comp_apply, Finset.image_image]
  rfl

theorem act_identity (u : Finset (Finset Cell)) : ferudunAct (Equiv.refl _) u = u := by
  unfold ferudunAct
  simp

theorem act_fixed_conjugate (σ τ : Perm) {u : Finset (Finset Cell)}
    (h : ferudunAct σ u = u) :
    ferudunAct ((τ.trans σ).trans τ.symm) (ferudunAct τ u) = ferudunAct τ u := by
  rw [act_compose, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl,
    ← act_compose, h]

end FerudunSymmetry
