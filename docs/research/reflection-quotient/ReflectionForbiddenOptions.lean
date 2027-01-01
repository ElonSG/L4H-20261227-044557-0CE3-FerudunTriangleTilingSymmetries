import CertificateTwelve

namespace FerudunReflection

def legalAgainstCovered (n : ℕ) (covered : Piece) (p : Piece) : Prop :=
  (∀ x ∈ p, x 0 + x 1 + x 2 = 3 * (n : ℤ) ∧ boardCondition x) ∧
    (mirrorPiece p = p ∨ Disjoint p (mirrorPiece p)) ∧
    Disjoint ((orbitBlock p).image halfRep) covered

instance (n : ℕ) (covered p : Piece) : Decidable (legalAgainstCovered n covered p) := by
  unfold legalAgainstCovered
  infer_instance

def avoidingOptions (n : ℕ) (source covered : Piece) (pivot : Cell) : Finset Piece :=
  ((Finset.univ : Finset (Equiv.Perm (Fin 3))).biUnion fun σ =>
    ({1, -1} : Finset ℤ).biUnion fun e =>
      (((source.filter fun anchor => ∀ i, (pivot i - e * anchor (σ i)) % 3 = 0).image fun anchor =>
        (source.image (transform σ e anchor pivot))).filter fun p => legalAgainstCovered n covered p)).image
    fun p => (orbitBlock p).image halfRep

theorem localOptions_subset_avoiding {n : ℕ} {source covered : Piece} {pivot : Cell} :
    localOptions n source (halfBoard n \ covered) pivot ⊆ avoidingOptions n source covered pivot := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨σ, hσ, ho⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨e, he, hp⟩ := Finset.mem_biUnion.mp ho
  obtain ⟨hplace, hlegal⟩ := Finset.mem_filter.mp hp
  have hd : Disjoint ((orbitBlock p).image halfRep) covered := by
    exact Finset.disjoint_left.mpr (fun x hx => (Finset.mem_sdiff.mp (hlegal.2.2 hx)).2)
  exact Finset.mem_image.mpr ⟨p, Finset.mem_biUnion.mpr ⟨σ, hσ,
    Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hplace, hlegal.1, hlegal.2.1, hd⟩⟩⟩, rfl⟩

def checkCovered (n : ℕ) (source : Piece) : ℕ → Piece → CoverRefutation → Bool
  | 0, _, _ => false
  | fuel + 1, covered, .node pivot children =>
    decide (pivot ∈ halfBoard n \ covered) &&
      decide (∀ b ∈ avoidingOptions n source covered pivot,
        ∃ row ∈ children, row.1 = b ∧ checkCovered n source fuel (covered ∪ b) row.2 = true)

theorem checkCovered_implies_local {n fuel : ℕ} {source covered : Piece} {c : CoverRefutation}
    (h : checkCovered n source fuel covered c = true) :
    checkRefutation (localOptions n source) fuel (halfBoard n \ covered) c = true := by
  induction fuel generalizing covered c with
  | zero => simp [checkCovered] at h
  | succ fuel ih =>
    cases c with
    | node pivot children =>
      simp only [checkCovered, Bool.and_eq_true_iff, decide_eq_true_eq] at h
      simp only [checkRefutation, Bool.and_eq_true_iff, decide_eq_true_eq]
      refine ⟨h.1, ?_⟩
      intro b hb
      obtain ⟨row, hrow, heq, hc⟩ := h.2 b (localOptions_subset_avoiding hb)
      refine ⟨row, hrow, heq, ?_⟩
      have hleft : (halfBoard n \ covered) \ b = halfBoard n \ (covered ∪ b) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        tauto
      rw [hleft]
      exact ih hc

def coveredCertificate (shape : Piece) (tree : CoverRefutation) (depth : ℕ) : Prop :=
  checkCovered 12 (orbitBlock shape) depth ∅ tree = true

instance (shape : Piece) (tree : CoverRefutation) (depth : ℕ) :
    Decidable (coveredCertificate shape tree depth) := by
  unfold coveredCertificate
  infer_instance

end FerudunReflection

#print axioms FerudunReflection.checkCovered_implies_local
