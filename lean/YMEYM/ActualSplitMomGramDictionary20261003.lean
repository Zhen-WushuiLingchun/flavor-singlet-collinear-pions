/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-splitmom-gram-dictionary-20261003/ActualSplitMomGramDictionary20261003.lean`.
Original SHA-256 `185b2e3303b84ffc9b6045ecd9d85ef8e1d32745bde72500d4e73f37f6972dfb`. -/
import YMEYM.ActualFiniteGramMass20261003

/-! Three actual splitMom channel masses and their exhaustive dictionary.
The two parents have identical literal momentum Pdisk/2. No disk-parent
on-shell constraint, cut equation, or nonzero-channel assumption is required. -/

set_option autoImplicit false

namespace YMEYM.ActualSplitMomGramDictionary20261003

open YMEYM.TensorGenerators275 YMEYM.ActualSplitMomWord20261003
  YMEYM.FiniteEdgeGram20261003 YMEYM.ActualFiniteGramMass20261003

noncomputable section

variable {h : ℕ} {K σ : Type*} [Field K] [Fintype σ]

/-- c=0: the actual word contains only its finite set of hard labels. -/
theorem splitMom_mass_no_parent (G : Matrix σ σ K) (hG : G.IsSymm)
    (p : ℕ → σ → K)
    (hk : ∀ i : Fin h, dot G (p (i.val + 1)) (p (i.val + 1)) = 0)
    (v : List ℕ) (hv : v.Nodup) (hl : WordLabels h v) (hc : parentCount h v = 0) :
    dot G (mom (splitMom h p (Pdisk h p)) v) (mom (splitMom h p (Pdisk h p)) v) =
      hardMass (wordHardSet h v) (actualEdgeGram G p) := by
  rw [mom_splitMom_eq_hardVectorSum_add_parents p (Pdisk h p) v hv hl, hc]
  simp only [Nat.cast_zero, zero_smul, add_zero]
  exact actual_hard_mass G hG p hk _

section ParentChannels

variable [CharZero K]

/-- c=1: either one of the two literal P/2 parents has the same half mass. -/
theorem splitMom_mass_one_parent (G : Matrix σ σ K) (hG : G.IsSymm)
    (p : ℕ → σ → K)
    (hk : ∀ i : Fin h, dot G (p (i.val + 1)) (p (i.val + 1)) = 0)
    (v : List ℕ) (hv : v.Nodup) (hl : WordLabels h v) (hc : parentCount h v = 1) :
    dot G (mom (splitMom h p (Pdisk h p)) v) (mom (splitMom h p (Pdisk h p)) v) =
      halfMass (wordHardSet h v) (actualEdgeGram G p) := by
  rw [mom_splitMom_eq_hardVectorSum_add_parents p (Pdisk h p) v hv hl, hc]
  simp only [Nat.cast_one, one_smul]
  exact actual_half_mass G hG p hk _

/-- c=2: both actual parents sum to Pdisk, giving the complementary hard mass. -/
theorem splitMom_mass_two_parents (G : Matrix σ σ K) (hG : G.IsSymm)
    (p : ℕ → σ → K)
    (hk : ∀ i : Fin h, dot G (p (i.val + 1)) (p (i.val + 1)) = 0)
    (v : List ℕ) (hv : v.Nodup) (hl : WordLabels h v) (hc : parentCount h v = 2) :
    dot G (mom (splitMom h p (Pdisk h p)) v) (mom (splitMom h p (Pdisk h p)) v) =
      hardMass (wordHardSet h v)ᶜ (actualEdgeGram G p) := by
  rw [mom_splitMom_eq_hardVectorSum_add_parents p (Pdisk h p) v hv hl, hc]
  have h2 : (2 : K) ≠ 0 := by norm_num
  simp only [Nat.cast_ofNat, smul_smul, mul_inv_cancel₀ h2, one_smul]
  rw [hardVectorSum_add_parent, dot_neg_left, dot_neg_right, neg_neg]
  exact actual_hard_mass G hG p hk _

/-- All legal Nodup actual words are covered, including empty hard sets.
This is a mass dictionary, not a statement about cut regularity or residues. -/
theorem splitMom_mass_dictionary (G : Matrix σ σ K) (hG : G.IsSymm)
    (p : ℕ → σ → K)
    (hk : ∀ i : Fin h, dot G (p (i.val + 1)) (p (i.val + 1)) = 0)
    (v : List ℕ) (hv : v.Nodup) (hl : WordLabels h v) :
    dot G (mom (splitMom h p (Pdisk h p)) v) (mom (splitMom h p (Pdisk h p)) v) =
      if parentCount h v = 0 then hardMass (wordHardSet h v) (actualEdgeGram G p)
      else if parentCount h v = 1 then halfMass (wordHardSet h v) (actualEdgeGram G p)
      else hardMass (wordHardSet h v)ᶜ (actualEdgeGram G p) := by
  classical
  rcases parentCount_trichotomy (h := h) v hv with hc | hc | hc
  · simpa only [hc, ite_true] using splitMom_mass_no_parent G hG p hk v hv hl hc
  · simpa only [hc, Nat.one_ne_zero, ite_false, ite_true] using
      splitMom_mass_one_parent G hG p hk v hv hl hc
  · simpa only [hc, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ite_false] using
      splitMom_mass_two_parents G hG p hk v hv hl hc

end ParentChannels

end

end YMEYM.ActualSplitMomGramDictionary20261003
