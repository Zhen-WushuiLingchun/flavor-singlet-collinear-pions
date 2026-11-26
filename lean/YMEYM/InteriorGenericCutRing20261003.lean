import YMEYM.LinearDivisorCriterion255
import YMEYM.FiniteEdgeGram20261003

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/actual-generic-divisor-locality-20261003/InteriorGenericCutRing20261003.lean`.
Original SHA-256 `98026668566cd6fa77a93d6a5507c6ec70d23d621337327995df65f07190e7ea`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.InteriorGenericCutRing20261003

open MvPolynomial YMEYM.LinearDivisorCriterion255 YMEYM.FiniteEdgeGram20261003

open scoped BigOperators

noncomputable section

section Retraction

variable {k σ : Type*} [Field k] [Fintype σ]

def doubleRetraction (c b : σ → k) (a z : σ) :
    MvPolynomial σ k →+* MvPolynomial σ k := by
  classical
  exact (psi b z).toRingHom.comp (psi c a).toRingHom

theorem ker_doubleRetraction (c b : σ → k) (a z : σ)
    (hca : c a = 1) (hba : b a = 0) (hbz : b z = 1) :
    RingHom.ker (doubleRetraction c b a z) = Ideal.span {linForm c,linForm b} := by
  classical
  have hc : doubleRetraction c b a z (linForm c) = 0 := by
    change psi b z (psi c a (linForm c)) = 0
    rw [psi_linForm c a (by simp [hca]),map_zero]
  have hb : doubleRetraction c b a z (linForm b) = 0 := by
    change psi b z (psi c a (linForm b)) = 0
    rw [psi_linForm_general,hba,C_0,zero_mul,sub_zero,
      psi_linForm b z (by simp [hbz])]
  apply le_antisymm
  · intro P hP
    have h₁ : P - psi c a P ∈ Ideal.span {linForm c,linForm b} :=
      (Ideal.span_mono (by simp)) (sub_psi_mem c a P)
    have h₂ : psi c a P - psi b z (psi c a P) ∈ Ideal.span {linForm c,linForm b} :=
      (Ideal.span_mono (by simp)) (sub_psi_mem b z (psi c a P))
    have hh := (Ideal.span {linForm c,linForm b}).add_mem h₁ h₂
    have hz : psi b z (psi c a P) = 0 := RingHom.mem_ker.mp hP
    simpa only [hz,sub_zero,sub_add_cancel] using hh
  · apply Ideal.span_le.mpr
    intro P hP
    rcases Set.mem_insert_iff.mp hP with rfl | hP
    · exact RingHom.mem_ker.mpr hc
    · have hp := Set.mem_singleton_iff.mp hP
      subst P
      exact RingHom.mem_ker.mpr hb

theorem span_pair_isPrime (c b : σ → k) (a z : σ)
    (hca : c a = 1) (hba : b a = 0) (hbz : b z = 1) :
    (Ideal.span {linForm c,linForm b}).IsPrime := by
  rw [← ker_doubleRetraction c b a z hca hba hbz]
  exact RingHom.ker_isPrime _

end Retraction

variable {h : ℕ} {k τ : Type*} [Field k] [Fintype τ]

abbrev Vars (h : ℕ) (τ : Type*) := Edge h ⊕ τ

abbrev Ambient (k : Type*) (h : ℕ) (τ : Type*) [Field k] := MvPolynomial (Vars h τ) k

def liftCoeff (f : Edge h → k) : Vars h τ → k
  | .inl e => f e
  | .inr _ => 0

def totalPoly : Ambient k h τ := linForm (liftCoeff (τ := τ) (totalCoeff h))

def crossPoly (I : Finset (Fin h)) : Ambient k h τ :=
  linForm (liftCoeff (τ := τ) (crossCoeff I))

def cutIdeal (I : Finset (Fin h)) : Ideal (Ambient k h τ) :=
  Ideal.span {totalPoly,crossPoly I}

abbrev Conserved (k : Type*) (h : ℕ) (τ : Type*) [Field k] [Fintype τ] :=
  Ambient k h τ ⧸ Ideal.span {totalPoly}

abbrev CutQuotient (k : Type*) (τ : Type*) [Field k] [Fintype τ] (I : Finset (Fin h)) :=
  Ambient k h τ ⧸ cutIdeal I

theorem exists_internal_cross_pivots {I : Finset (Fin h)}
    (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card) :
    ∃ a z : Edge h, crossCoeff (K := k) I a = 0 ∧ crossCoeff (K := k) I z = 1 := by
  classical
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0 < Iᶜ.card)
  have ht' : t ∉ I := Finset.mem_compl.mp ht
  have hit : i ≠ t := by intro hh; exact ht' (hh ▸ hi)
  have ha : ∃ a : Edge h, crossCoeff (K := k) I a = 0 := by
    rcases lt_or_gt_of_ne hij with hij | hji
    · refine ⟨⟨(i,j),hij⟩,?_⟩
      exact (crossPair_eq_zero_iff I i j).mpr (by simp [hi,hj])
    · refine ⟨⟨(j,i),hji⟩,?_⟩
      exact (crossPair_eq_zero_iff I j i).mpr (by simp [hi,hj])
  have hz : ∃ z : Edge h, crossCoeff (K := k) I z = 1 := by
    rcases lt_or_gt_of_ne hit with hit | hti
    · exact ⟨⟨(i,t),hit⟩,(crossPair_eq_one_iff I i t).mpr (Or.inl ⟨hi,ht'⟩)⟩
    · exact ⟨⟨(t,i),hti⟩,(crossPair_eq_one_iff I t i).mpr (Or.inr ⟨ht',hi⟩)⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨z,hz⟩ := hz
  exact ⟨a,z,ha,hz⟩

theorem cutIdeal_isPrime {I : Finset (Fin h)} (hI : 2 ≤ I.card) (hJ : 2 ≤ Iᶜ.card) :
    (cutIdeal (k := k) (τ := τ) I).IsPrime := by
  classical
  obtain ⟨a,z,ha,hz⟩ := exists_internal_cross_pivots (k := k) hI hJ
  exact span_pair_isPrime (liftCoeff (τ := τ) (totalCoeff h)) (liftCoeff (crossCoeff I))
    (.inl a) (.inl z) rfl ha hz

instance cutIdealPrime (I : Finset (Fin h)) [Fact (2 ≤ I.card)] [Fact (2 ≤ Iᶜ.card)] :
    (cutIdeal (k := k) (τ := τ) I).IsPrime := cutIdeal_isPrime Fact.out Fact.out

abbrev CutField (k : Type*) (τ : Type*) [Field k] [Fintype τ] (I : Finset (Fin h)) :=
  FractionRing (CutQuotient k τ I)

variable (k τ) (I : Finset (Fin h)) [Fact (2 ≤ I.card)] [Fact (2 ≤ Iᶜ.card)]

def genericMap : Ambient k h τ →+* CutField k τ I :=
  (algebraMap (CutQuotient k τ I) (CutField k τ I)).comp (Ideal.Quotient.mk (cutIdeal I))

omit [Fact (2 ≤ I.card)] [Fact (2 ≤ Iᶜ.card)] in
theorem ker_genericMap : RingHom.ker (genericMap k τ I) = cutIdeal I := by
  ext P
  rw [RingHom.mem_ker]
  change algebraMap (CutQuotient k τ I) (CutField k τ I)
    (Ideal.Quotient.mk (cutIdeal I) P) = 0 ↔ P ∈ cutIdeal I
  rw [map_eq_zero_iff _ (IsFractionRing.injective (CutQuotient k τ I) _),
    Ideal.Quotient.eq_zero_iff_mem]

def genericEdge (e : Edge h) : CutField k τ I := genericMap k τ I (X (.inl e))

def genericExtra (t : τ) : CutField k τ I := genericMap k τ I (X (.inr t))

def conservedGenericMap : Conserved k h τ →+* CutField k τ I :=
  Ideal.Quotient.lift (Ideal.span {totalPoly}) (genericMap k τ I) (by
    intro P hP
    apply RingHom.mem_ker.mp
    rw [ker_genericMap]
    exact (Ideal.span_mono (by simp)) hP)

def conservedCross : Conserved k h τ := Ideal.Quotient.mk _ (crossPoly I)

omit [Fact (2 ≤ I.card)] [Fact (2 ≤ Iᶜ.card)] in
theorem ker_conservedGenericMap : RingHom.ker (conservedGenericMap k τ I) =
    Ideal.span {conservedCross k τ I} := by
  unfold conservedGenericMap
  erw [Ideal.ker_quotient_lift]
  rw [ker_genericMap,cutIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  have hz : Ideal.Quotient.mk (Ideal.span {totalPoly (k := k) (h := h) (τ := τ)})
      totalPoly = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [hz,Ideal.span_insert_zero]
  rfl

end

end YMEYM.InteriorGenericCutRing20261003

