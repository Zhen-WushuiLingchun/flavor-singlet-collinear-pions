import YMEYM.ActualWeightedBoundary

/-! Terminal correction transport away from the diagonal. This isolates the
remaining genuine diagonal obligation from the already closed whole-block
L/B transport. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.DotsCorrectionOffDiagonal

noncomputable section

open DiskPeriodBG DiskKernelRows DiskTwoCurrentLinear
open TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral

variable {K : Type*} [Field K] {g : ℕ → ℕ} {κ : ℕ}

theorem C_end_off (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (hσ : σ.Perm T)
    (GG : GoodB g κ T) (hcut : pairSum t σ = 0)
    (P Q : List ℕ) (hP : κ ∉ P) (hQ : κ ∉ Q) (hPQ : P ≠ Q) :
    WS T f (fun τ => Cv t (E g κ σ (P ++ [κ])) (E g κ τ (Q ++ [κ]))) =
      f σ * Cv (ctab t g κ σ) (P ++ [κ]) (Q ++ [κ]) := by
  have hσne : σ ≠ [] := by
    intro h
    subst σ
    exact hTne (by simpa using hσ.symm)
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil T hTne
  have G := GG.toGood hr
  have hm : P.map g ≠ Q.map g := fun e => hPQ ((GG.map_inj hP hQ).mp e)
  have hword := WS_congr T f
    (fun τ => Cv t (P.map g ++ σ) (Q.map g ++ τ))
    (fun τ => if σ = τ then Cv t (P.map g) (Q.map g) -
      (σ.map fun y => Bv t y (P.map g) (Q.map g)).sum else 0) (by
        intro τ hτ
        rw [Cv_off t hm (fun a ha haT => GG.free hP haT ha)
          (fun a ha haT => GG.free hQ haT ha) τ σ
          (fun a ha => hσ.subset ha) (fun a ha => hτ.subset ha)
          (hσ.length_eq.trans hτ.length_eq.symm), hcut, zero_mul, sub_zero])
  simp only [E_snoc_k_free _ hP, E_snoc_k_free _ hQ]
  rw [hword, WS_point T f hTnd hσ, Cv_snoc, ite_eq_left rfl,
    Cv_free t σ G Q P hP hQ, Bv_free_kB t GG hσne (fun a ha => hσ.subset ha) hP hQ]
  ring

theorem pairSum_sp (s : ℕ → ℕ → K) (σ : List ℕ) :
    pairSum (sp s) σ = sA s σ := by
  induction σ with
  | nil => rfl
  | cons a σ ih => simp only [pairSum, DiskPeriodBG.sA, ih]

variable [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]
open HardCutResidueFormula229 (k0 s0)

omit [CharZero K] in
/-- Actual terminal correction transport for distinct exterior prefixes.
The cut and the full proper domain are raw physical hypotheses; the block
numerator and literal table are fixed to their actual definitions. -/
theorem actual_C_end_off (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σ : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (GG : GoodB g κ T) (P D : List ℕ) (hP : κ ∉ P) (hD : κ ∉ D) (hPD : P ≠ D) :
    WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
      (fun τ => Cv (sp (s0 G q Q n)) (E g κ σ (P ++ [κ])) (E g κ τ (D ++ [κ]))) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
        Cv (ctab (sp (s0 G q Q n)) g κ σ) (P ++ [κ]) (D ++ [κ]) := by
  have hTne : T ≠ [] := by intro e; simp [e] at hT3
  have hcut : pairSum (sp (s0 G q Q n)) σ = 0 := by
    rw [pairSum_sp, TDomainFactorisation240.sA_s0_block G q Q hsymm hKnull
      (fun i hi => hTb i (hσ.subset hi))]
    rw [(hσ.map (k0 q Q n)).sum_eq, hTcut]
  exact C_end_off _ T σ _ hTnd hTne hσ GG hcut P D hP hD hPD

/-- Full actual correction transport for unequal collapsed row and column.
The recursion includes both mixed marker/external endpoint cases and every
common external suffix. The diagonal case is deliberately excluded. -/
theorem actual_C_fact_off (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σ : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (GG : GoodB g κ T) (δ : List ℕ) :
    ∀ β : List ℕ, β.Nodup → κ ∈ β → δ.Nodup → κ ∈ δ → β ≠ δ →
      (1 :: E g κ σ β).Nodup →
      (∀ i ∈ 1 :: E g κ σ β, 1 ≤ i ∧ i ≤ n - 2) →
      (E g κ T δ).Nodup → 1 ∉ E g κ T δ →
      WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
        (fun τ => Cv (sp (s0 G q Q n)) (E g κ σ β) (E g κ τ δ)) =
        CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
          Cv (ctab (sp (s0 G q Q n)) g κ σ) β δ := by
  have hσne : σ ≠ [] := by
    intro h
    have hl := hσ.length_eq
    simp [h] at hl
    omega
  induction δ using List.reverseRecOn with
  | nil => intro β _ _ _ h; exact absurd h List.not_mem_nil
  | append_singleton δ d ih =>
    intro β hβ hkβ hδ hkδ hne hrownd hrowb hcolnd hcol1
    cases β using List.reverseRecOn with
    | nil => exact absurd hkβ List.not_mem_nil
    | append_singleton β b _ =>
      by_cases hb : b = κ <;> by_cases hd : d = κ
      · subst b d
        exact actual_C_end_off G q Q n T σ hTnd hTb hT3 hσ hsymm hKnull hTcut
          GG β δ (not_mem_mid hβ).1 (not_mem_mid hδ).1
          (fun e => hne (congrArg (fun W => W ++ [κ]) e))
      · subst b
        have hβ' := (not_mem_mid hβ).1
        have hz : WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
            (fun τ => Cv (sp (s0 G q Q n))
              (E g κ σ (β ++ [κ])) (E g κ τ (δ ++ [d]))) = 0 := by
          apply WS_zero
          intro τ _
          obtain ⟨A, a, ha⟩ : ∃ A a, σ = A ++ [a] :=
            ⟨σ.dropLast, σ.getLast hσne, (List.dropLast_append_getLast hσne).symm⟩
          have haT : a ∈ T := hσ.subset (by rw [ha]; simp)
          rw [E_snoc_k_free _ hβ', E_snoc_ne hd, ha, ← List.append_assoc, Cv_snoc,
            ite_eq_right (show a ≠ g d from fun e => GG.avoid d hd (e ▸ haT))]
        rw [hz, Cv_snoc, ite_eq_right (fun e => hd e.symm), mul_zero]
      · subst d
        have hδ' := (not_mem_mid hδ).1
        have hz : WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
            (fun τ => Cv (sp (s0 G q Q n))
              (E g κ σ (β ++ [b])) (E g κ τ (δ ++ [κ]))) = 0 := by
          apply WS_zero
          intro τ hτ
          have hτne : τ ≠ [] := by
            intro e
            have hl := hτ.length_eq
            simp [e] at hl
            omega
          obtain ⟨D, a, ha⟩ : ∃ D a, τ = D ++ [a] :=
            ⟨τ.dropLast, τ.getLast hτne, (List.dropLast_append_getLast hτne).symm⟩
          have haT : a ∈ T := hτ.subset (by rw [ha]; simp)
          rw [E_snoc_ne hb, E_snoc_k_free _ hδ', ha, ← List.append_assoc, Cv_snoc,
            ite_eq_right (show g b ≠ a from fun e => GG.avoid b hb (e.symm ▸ haT))]
        rw [hz, Cv_snoc, ite_eq_right hb, mul_zero]
      · have hβn : β.Nodup := hβ.sublist (List.sublist_append_left _ _)
        have hδn : δ.Nodup := hδ.sublist (List.sublist_append_left _ _)
        have hkβ' : κ ∈ β := by
          rcases List.mem_append.mp hkβ with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h).symm hb
        have hkδ' : κ ∈ δ := by
          rcases List.mem_append.mp hkδ with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h).symm hd
        have hre : 1 :: E g κ σ (β ++ [b]) = (1 :: E g κ σ β) ++ [g b] := by
          rw [E_snoc_ne hb]
          rfl
        have hrownd' : (1 :: E g κ σ β).Nodup := by
          rw [hre] at hrownd
          exact hrownd.sublist (List.sublist_append_left _ _)
        have hrowb' : ∀ i ∈ 1 :: E g κ σ β, 1 ≤ i ∧ i ≤ n - 2 := by
          intro i hi
          apply hrowb i
          rw [hre]
          exact List.mem_append_left _ hi
        have hcolnd' : (E g κ T δ).Nodup := by
          rw [E_snoc_ne hd] at hcolnd
          exact hcolnd.sublist (List.sublist_append_left _ _)
        have hcol1' : 1 ∉ E g κ T δ := by
          intro h
          apply hcol1
          rw [E_snoc_ne hd]
          exact List.mem_append_left _ h
        simp only [E_snoc_ne hb, E_snoc_ne hd, Cv_snoc]
        by_cases hbd : b = d
        · subst d
          simp only [ite_true]
          rw [WS_sub, ih β hβn hkβ' hδn hkδ'
            (fun e => hne (congrArg (fun W => W ++ [b]) e)) hrownd' hrowb' hcolnd' hcol1',
            ActualWeightedBoundary.actual_B_fact G q Q n T σ hTnd hTb hT3 hTodd hσ
              hsymm hKnull hhard hTcut GG β δ hβn hkβ' hδn hkδ'
              hrownd' hrowb' hcolnd' hcol1' hb]
          ring
        · have hg : g b ≠ g d := fun e => hbd (GG.inj b d hb hd e)
          simp only [ite_eq_right hbd, ite_eq_right hg, mul_zero]
          simp [WS]

/-- Actual period transport on every unequal collapsed row and column.
This is the full off-diagonal P branch, not a row-projection assertion. -/
theorem actual_P_fact_off (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (T σ : List ℕ)
    (hTnd : T.Nodup) (hTb : ∀ i ∈ T, 1 ≤ i ∧ i ≤ n - 2)
    (hT3 : 3 ≤ T.length) (hTodd : T.length % 2 = 1) (hσ : σ.Perm T)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (ChiralSoftRegular.atZero (q i)) (ChiralSoftRegular.atZero (q i)) = 0)
    (hhard : HardChannelSimplePole223.HardGenericExcept (Matrix.toBilin' G)
      (fun i => ChiralSoftRegular.atZero (q i)) n T.toFinset)
    (hTcut : Matrix.toBilin' G (T.map (k0 q Q n)).sum (T.map (k0 q Q n)).sum = 0)
    (GG : GoodB g κ T) (β δ : List ℕ)
    (hβ : β.Nodup) (hkβ : κ ∈ β) (hδ : δ.Nodup) (hkδ : κ ∈ δ) (hne : β ≠ δ)
    (hrownd : (1 :: E g κ σ β).Nodup)
    (hrowb : ∀ i ∈ 1 :: E g κ σ β, 1 ≤ i ∧ i ≤ n - 2)
    (hcolnd : (E g κ T δ).Nodup) (hcol1 : 1 ∉ E g κ T δ)
    {e : ℕ} (he : e ≠ κ) :
    WS T (fun τ => CayleyTrees.numer (Matrix.toBilin' G) (τ.map (k0 q Q n)))
      (fun τ => Pv (sp (s0 G q Q n)) (g e) (E g κ σ β) (E g κ τ δ)) =
      CayleyTrees.numer (Matrix.toBilin' G) (σ.map (k0 q Q n)) *
        Pv (ctab (sp (s0 G q Q n)) g κ σ) e β δ := by
  unfold Pv
  rw [WS_sub, actual_C_fact_off G q Q n T σ hTnd hTb hT3 hTodd hσ hsymm hKnull
    hhard hTcut GG δ β hβ hkβ hδ hkδ hne hrownd hrowb hcolnd hcol1,
    ActualWeightedBoundary.actual_B_fact G q Q n T σ hTnd hTb hT3 hTodd hσ hsymm hKnull
      hhard hTcut GG β δ hβ hkβ hδ hkδ hrownd hrowb hcolnd hcol1 he]
  ring

end

end YMEYM.DotsCorrectionOffDiagonal
