import YMEYM.Round8SoftGeometry
import YMEYM.ActualVectorCutSewing

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open YMEYM Matrix TensorGenerators275
open TensorSpecialization281 TensorSpecialization281.LocalSpec

variable {R K σ : Type*} [CommRing R] [IsDomain R] [CharZero R] [Field K] [Fintype σ]
variable {ev : R →+* K} {ε : R} {n ell j : ℕ} {G : Matrix σ σ (FractionRing R)}
variable {k : ℕ → σ → FractionRing R} {kh : σ → FractionRing R}
variable {pre post : List ℕ} {s0 : ℕ → ℕ → K} {t0 : ℕ → K}

local notation "F₀" => FractionRing R

private def slotBasis (L : Type*) [Field L] (n r : ℕ) : Fin n → L :=
  fun a => if r = a.val + 1 then 1 else 0

/-- A basis realization depending only on the normalized scalar pairings.
The eliminated momentum is a hard anchor, so the soft basis vector carries
the parameter while all the vertex pairings have regular specialization. -/
theorem softPath_normalized_chart
    (h : SoftPath ev ε n G k kh pre ell post s0 t0) (hε : ε ≠ 0)
    (hj : j ∈ pre ++ post) :
    ∃ (A : Matrix (Fin n) (Fin n) F₀) (p : ℕ → Fin n → F₀) (b : ℕ → Fin n → K)
      (B : Matrix (Fin n) (Fin n) K) (M : Matrix σ (Fin n) F₀),
      Mᵀ * G * M = A ∧ A.IsSymm ∧
      (∀ r, 1 ≤ r → r ≤ n → M *ᵥ p r = k r) ∧
      mom p (List.range' 1 n) = 0 ∧ b ell = 0 ∧
      (ringAt ev).RelM ((2 : F₀) • A) B ∧ (∀ r, (ringAt ev).RelV (p r) (b r)) := by
  let W := pre ++ ell :: post
  let Z := List.range' 1 n
  let Y := Z.erase j
  have hh := h
  obtain ⟨hp, hE0, hG, hnull, hcon, hsoft, hpair, hdir, _, _⟩ := hh
  have hnd := hp.nodup_iff.mpr List.nodup_range'
  have hjw : j ∈ W := by
    simp only [W, List.mem_append, List.mem_cons, List.mem_append] at hj ⊢
    tauto
  have hℓ : ell ∈ W := by simp [W]
  have hne : ell ≠ j := by
    intro he
    subst j
    have hj' := List.mem_append.mp hj
    have hh := List.nodup_append.mp hnd
    rcases hj' with h1 | h2
    · exact hh.2.2 ell h1 ell (by simp) rfl
    · exact (List.nodup_cons.mp hh.2.1).1 h2
  have hlegal (r : ℕ) (hr : r ∈ W) : 1 ≤ r ∧ r ≤ n := by
    have hh := List.mem_range'_1.mp (hp.mem_iff.mp hr)
    omega
  have hE : (algebraMap R F₀) ε ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr hε
  have hkh : dot G kh kh = 0 := by
    have hz := hnull ell (hlegal ell hℓ).1 (hlegal ell hℓ).2
    rw [hsoft, dot_smul_left, dot_smul_right] at hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hE)).resolve_left hE
  let slot (d : Fin n) : σ → F₀ :=
    if d.val + 1 = ell then kh else k (d.val + 1)
  let M := TensorNaturality275.slotMatrix slot
  let A := TensorNaturality275.gram G slot
  let B : Matrix (Fin n) (Fin n) K := fun a b =>
    if a.val+1 = ell then (if b.val+1 = ell then 0 else t0 (b.val+1))
    else if b.val+1 = ell then t0 (a.val+1) else s0 (a.val+1) (b.val+1)
  let P (r : ℕ) : Fin n → F₀ := if r = ell then (algebraMap R F₀ ε) • slotBasis F₀ n r else slotBasis F₀ n r
  let Q (r : ℕ) : Fin n → K := if r = ell then 0 else slotBasis K n r
  let p (r : ℕ) := if r = j then -mom P Y else P r
  let b (r : ℕ) := if r = j then -mom Q Y else Q r
  let S := ringAt ev
  have hM : Mᵀ * G * M = A := TensorNaturality275.slotMatrix_isometry _ _
  have hsymm : A.IsSymm := by ext a b; exact dot_comm hG _ _
  have hhard (a : Fin n) (hne : a.val+1 ≠ ell) : a.val+1 ∈ pre ++ post := by
    have hZ : a.val+1 ∈ Z := by
      apply List.mem_range'_1.mpr
      have := a.isLt
      omega
    have hw := hp.mem_iff.mpr hZ
    simpa only [List.mem_append, List.mem_cons, hne, false_or] using hw
  have hB : S.RelM ((2 : F₀) • A) B := by
    intro a b
    apply (ringAt_iff ev).mpr
    change RegularAt ev (2 * dot G (slot a) (slot b)) (B a b)
    by_cases ha : a.val+1 = ell <;> by_cases hb : b.val+1 = ell
    · simpa only [slot, ha, hb, ite_true, hkh, mul_zero, B] using (regularAt_zero (ev := ev))
    · simpa only [slot, ha, hb, ite_true, ite_false, B] using hdir (b.val+1) (hhard b hb)
    · simpa only [slot, ha, hb, ite_true, ite_false, B, dot_comm hG kh (k (a.val+1))] using
        hdir (a.val+1) (hhard a ha)
    · simpa only [slot, ha, hb, ite_false, B] using hpair (a.val+1) (hhard a ha) (b.val+1) (hhard b hb)
  have hP : ∀ r, S.RelV (P r) (Q r) := by
    have hεR : S.Rel (algebraMap R F₀ ε) 0 :=
      (ringAt_iff ev).mpr (by rw [← hE0]; exact regularAt_of_base ε)
    have hbase (r : ℕ) : S.RelV (slotBasis F₀ n r) (slotBasis K n r) := by
      intro a
      unfold slotBasis
      split_ifs
      · exact (ringAt_iff ev).mpr regularAt_one
      · exact Rel.zero
    intro r
    by_cases hr : r = ell
    · simp only [P, Q, hr, ite_true]
      simpa only [zero_smul] using (hbase ell).smul hεR
    · simpa only [P, Q, hr, ite_false] using hbase r
  have hrel : ∀ r, S.RelV (p r) (b r) := by
    intro r
    by_cases hr : r = j
    · simpa only [p, b, hr, ite_true] using (relV_mom hP Y).neg
    · simpa only [p, b, hr, ite_false] using hP r
  have hjZ : j ∈ Z := hp.mem_iff.mp hjw
  have hdecomp : Z.Perm (j :: Y) := List.perm_cons_erase hjZ
  have hZn : Z.Nodup := List.nodup_range'
  have hYnot : j ∉ Y := hZn.not_mem_erase
  have hYP : mom p Y = mom P Y := by
    apply ActualVectorCutSewing.mom_congr_on_word
    intro a ha
    simp only [p, ite_eq_right (show a ≠ j from fun he => hYnot (he ▸ ha))]
  have hsum : mom p Z = 0 := by
    unfold mom
    rw [(hdecomp.map p).sum_eq]
    change p j + mom p Y = 0
    rw [hYP]
    simp [p]
  have hMP (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) : M *ᵥ P r = k r := by
    let i : Fin n := ⟨r-1, by omega⟩
    have hri : i.val+1 = r := by dsimp [i]; omega
    have hs : slotBasis F₀ n r = Pi.single i 1 := by
      funext a
      simp [slotBasis, ← hri, Pi.single_apply, Fin.ext_iff, eq_comm]
    have hg : M *ᵥ slotBasis F₀ n r = slot i := by
      rw [hs, Matrix.mulVec_single_one]
      rfl
    by_cases hre : r = ell
    · rw [show P r = (algebraMap R F₀ ε) • slotBasis F₀ n r by simp [P, hre], Matrix.mulVec_smul, hg]
      simpa only [slot, hri, hre, ite_true] using hsoft.symm
    · simpa only [P, hre, ite_false, slot, hri] using hg
  have hmp : ∀ r, 1 ≤ r → r ≤ n → M *ᵥ p r = k r := by
    intro r hr hrn
    by_cases hre : r = j
    · subst r
      have hh : M *ᵥ mom P Y = mom k Y := by
        rw [← TensorNaturality275.mom_map]
        apply ActualVectorCutSewing.mom_congr_on_word
        intro a ha
        have ha' := hlegal a (hp.mem_iff.mpr (List.mem_of_mem_erase ha))
        exact hMP a ha'.1 ha'.2
      have hc : k j + mom k Y = 0 := by
        rw [← mom_cons, mom, ← (hdecomp.map k).sum_eq]
        exact hcon
      simp only [p, ite_true, Matrix.mulVec_neg, hh]
      exact (eq_neg_of_add_eq_zero_left hc).symm
    · simpa only [p, hre, ite_false] using hMP r hr hrn
  refine ⟨A,p,b,B,M,hM,hsymm,hmp,hsum,?_,hB,hrel⟩
  simp [b,Q,hne]

end
end PionProjection.Contact
