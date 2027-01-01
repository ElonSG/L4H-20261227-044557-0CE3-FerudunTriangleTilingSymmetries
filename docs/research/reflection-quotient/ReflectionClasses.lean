import SymmetryConjugacy

namespace FerudunSymmetry

theorem nontrivial_involution_conjugate (σ : Perm)
    (hnontrivial : ∃ i, σ i ≠ i) (hinvolution : ∀ i, σ (σ i) = i) :
    ∃ τ : Perm, (τ.trans σ).trans τ.symm = Equiv.swap 0 1 := by
  have small :
      ∀ s : Perm, (∃ i, s i ≠ i) → (∀ i, s (s i) = i) →
        ∃ τ : Perm, ∀ i, ((τ.trans s).trans τ.symm) i = (Equiv.swap 0 1) i := by decide
  obtain ⟨τ, hτ⟩ := small σ hnontrivial hinvolution
  exact ⟨τ, Equiv.ext hτ⟩

theorem no_reflections_of_one {n : ℕ}
    (hcanonical : ∀ u, ferudunTiling n u → ferudunAct (Equiv.swap 0 1) u ≠ u) :
    ∀ σ : Perm, (∃ i, σ i ≠ i) → (∀ i, σ (σ i) = i) →
      ∀ u, ferudunTiling n u → ferudunAct σ u ≠ u := by
  intro σ hnontrivial hinvolution u htiling hfixed
  obtain ⟨τ, hτ⟩ := nontrivial_involution_conjugate σ hnontrivial hinvolution
  exact hcanonical (ferudunAct τ u) (act_tiling τ htiling) (hτ ▸ act_fixed_conjugate σ τ hfixed)

end FerudunSymmetry

#print axioms FerudunSymmetry.act_tiling
#print axioms FerudunSymmetry.no_reflections_of_one
