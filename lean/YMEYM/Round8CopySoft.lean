import YMEYM.Round8CopySoftRecursion
import YMEYM.Round8CopySoftChart
import YMEYM.Round8SoftWardRotation
import YMEYM.Round8Scaling

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open YMEYM Matrix TensorGenerators275
open TensorSpecialization281 TensorSpecialization281.LocalSpec
open CopySoftModel (dropSoft softSign current_pair_rel short_current_soft_rel root_numer_soft_rel)

private theorem projectedTree_congr_soft {F σ : Type*} [Field F] [CharZero F] [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ F) (x k : ℕ → σ → F) (i j : ℕ) {W : List ℕ} (hW : W ≠ [])
    (hk : ∀ a ∈ W, x a = k a) :
    projectedTree G x i j W = projectedTree G k i j W := by
  have hr : W.getLastD 0 ∈ W := by
    cases W with
    | nil => exact (hW rfl).elim
    | cons a v => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  simp only [projectedTree, ymAmp]
  congr 1
  · apply ActualVectorCutSewing.numer_congr_on_word
    · intro a ha
      rw [hk a ((List.dropLast_sublist W).subset ha)]
    · intro a ha
      rw [hk a ((List.dropLast_sublist W).subset ha)]
  · rw [hk _ hr]

private theorem null_pair_mass {F σ : Type*} [Field F] [Fintype σ]
    (A : Matrix σ σ F) (hA : A.IsSymm) (p : ℕ → σ → F) (r t : ℕ)
    (hr : dot A (p r) (p r) = 0) (ht : dot A (p t) (p t) = 0) :
    dot A (mom p [r,t]) (mom p [r,t]) = dot ((2 : F) • A) (p r) (p t) := by
  simp only [mom_cons, mom_nil, add_zero, dot_add_left, dot_add_right, hr, ht, zero_add,
    dot_comm hA (p t) (p r), CopySoftModel.double_momentum_coeff]
  ring

theorem copySoft : CopySoftContract := by
  intro R _ _ _ K _ σ _ _ ev ε G k kh n i j ell pre post s t hn h hi hj hij
  let F := FractionRing R
  let W := pre ++ ell :: post
  have hh := h
  obtain ⟨hperm, _, hG, hnull, hsum, hsoft, _, _, _, _⟩ := hh
  have hnd := hperm.nodup_iff.mpr List.nodup_range'
  have hlen : W.length = n := hperm.length_eq.trans (List.length_range' ..)
  have hell : ell ∈ W := by simp [W]
  have hWne : W ≠ [] := List.ne_nil_of_mem hell
  have hnot : ell ∉ pre ++ post := by
    intro hm
    rcases List.mem_append.mp hm with hpre | hpost
    · exact (List.nodup_append.mp hnd).2.2 ell hpre ell (by simp) rfl
    · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hpost
  have hei : ell ≠ i := fun h => hnot (h.symm ▸ hi)
  have hej : ell ≠ j := fun h => hnot (h.symm ▸ hj)
  have hwlive (r : ℕ) (hr : r ∈ W) : 1 ≤ r ∧ r ≤ n := by
    have h := List.mem_range'_1.mp (hperm.mem_iff.mp hr)
    omega
  have hhardmem (r : ℕ) (hr : r ∈ pre ++ post) : r ∈ W := by
    simp only [W, List.mem_append, List.mem_cons] at hr ⊢
    tauto
  by_cases hε : ε = 0
  · have hk0 : k ell = 0 := by rw [hsoft, hε, map_zero, zero_smul]
    let f : ℕ → DRFrame.DRIndex σ → F := fun r =>
      if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (k r)
    have hf0 : f ell = 0 := by
      funext r
      rcases r with r | (r | ⟨⟩) <;> simp [f, hei, hej, hk0, DRFrame.copy]
    let p : ℕ → DRFrame.DRIndex σ → F := fun r => DRFrame.phys (k r)
    have hY : ymAmp (DRFrame.drMetric G) p f W = 0 := by
      calc
        _ = ymAmp (DRFrame.drMetric G) p (Function.update f ell ((0 : F) • 0)) W := by
          rw [zero_smul, ← hf0, Function.update_eq_self]
        _ = 0 := by rw [ymAmp_update_smul _ _ _ W hnd ell hell, zero_mul]
    simpa only [projectedTree, ← hY] using (regularAt_zero (ev := ev))
  obtain ⟨A, p, b, B, M, hM, hA, hMcoord, hpcons, hbsoft, hB, hp⟩ :=
    softPath_normalized_chart h hε hj
  let m : List ℕ → F := fun X => dot A (mom p X) (mom p X)
  let c := pairMass s
  have hEq : projectedTree A p i j W = projectedTree G k i j W := by
    exact (projectedTree_map hM p i j W).symm.trans
      (projectedTree_congr_soft G _ k i j hWne fun a ha =>
        hMcoord a (hwlive a ha).1 (hwlive a ha).2)
  rw [← hEq]
  have hpNull (r : ℕ) (hr : r ∈ W) : dot A (p r) (p r) = 0 := by
    have hl := hwlive r hr
    rw [← TensorNaturality275.dot_map hM, hMcoord r hl.1 hl.2]
    exact hnull r hl.1 hl.2
  have hMassCompare (X : List ℕ) (hX : ∀ a ∈ X, a ∈ W) :
      m X = dot G (mom k X) (mom k X) := by
    have hm : M *ᵥ mom p X = mom k X := by
      rw [← TensorNaturality275.mom_map]
      apply ActualVectorCutSewing.mom_congr_on_word
      intro r hr
      have hh := hwlive r (hX r hr)
      exact hMcoord r hh.1 hh.2
    change dot A (mom p X) (mom p X) = _
    rw [← TensorNaturality275.dot_map hM, hm]
  have hreg (r : ℕ) (X : List ℕ) (hX : X <:+: W.rotate r) (h2 : 2 ≤ X.length)
      (hₙ : X.length + 2 ≤ W.length) : m X ≠ 0 := by
    rw [hMassCompare X (fun a ha => List.mem_rotate.mp (hX.subset ha))]
    exact softPath_nonzero_channels h hε hn r X hX h2 (by omega)
  have hcons : mom p W = 0 := ((hperm.map p).sum_eq).trans hpcons
  obtain ⟨w, hwrot, hndw, hiw, hmodel⟩ := projected_eq_rooted_model A hA p i j W hnd
    (hhardmem i hi) (hhardmem j hj) hij hpNull hcons hreg
  rw [hmodel]
  obtain ⟨rotateIdx, hWrot⟩ := hwrot
  have hlenw : w.length + 1 = n := by
    have hl := congrArg List.length hWrot
    simp only [List.length_rotate, List.length_append, List.length_singleton, hlen] at hl
    exact hl.symm
  have hiW (X : List ℕ) (hX : X <:+: w) : X <:+: W.rotate rotateIdx := by
    rw [hWrot]
    exact hX.trans ⟨[], [j], by simp⟩
  have hmemw (a : ℕ) (ha : a ∈ w) : a ∈ W := by
    apply List.mem_rotate.mp
    rw [hWrot]
    exact List.mem_append_left _ ha
  have hℓw : ell ∈ w := by
    have hh : ell ∈ w ++ [j] := by rw [← hWrot]; exact List.mem_rotate.mpr hell
    exact (List.mem_append.mp hh).resolve_right (fun h => hej (List.mem_singleton.mp h))
  have hMreg (X : List ℕ) (hX : X <:+: w) (hmin : 2 ≤ (dropSoft ell X).length)
      (hmax : (dropSoft ell X).length + 2 ≤ w.length) :
      (ringAt ev).Rel (m X) (c (dropSoft ell X)) ∧ c (dropSoft ell X) ≠ 0 := by
    obtain ⟨hzero, hregX⟩ := softPath_regular_hard_channel_value h (hiW X hX)
      (by exact hmin) (by change (dropSoft ell X).length + 3 ≤ n; omega)
    rw [hMassCompare X (fun a ha => hmemw a (hX.subset ha))]
    exact ⟨(ringAt_iff ev).mpr hregX, hzero⟩
  have hPair (r : ℕ) (hpair : [ell,r] <:+: w ∨ [r,ell] <:+: w) (hr : r ≠ ell) :
      CopySoftModel.RelState (ringAt ev) (CopySoftModel.current ((2 : F) • A) p m i [ell,r])
          (CopySoftModel.current B b c i [r]) ∧
        CopySoftModel.RelState (ringAt ev) (CopySoftModel.current ((2 : F) • A) p m i [r,ell])
          (-CopySoftModel.current B b c i [r]) := by
    have hrw : r ∈ W := hmemw r (hpair.elim (fun he => he.subset (by simp)) (fun he => he.subset (by simp)))
    have hmass := null_pair_mass A hA p ell r (hpNull ell hell) (hpNull r hrw)
    have hmass' : m [r,ell] = dot ((2 : F) • A) (p ell) (p r) := by
      change dot A (mom p [r,ell]) (mom p [r,ell]) = _
      rw [null_pair_mass A hA p r ell (hpNull r hrw) (hpNull ell hell),
        CopySoftModel.double_momentum_coeff, CopySoftModel.double_momentum_coeff, dot_comm hA (p r) (p ell)]
    have hsym : (((2 : F) • A) : Matrix _ _ F).IsSymm := by
      ext x y
      change (2 : F) * A y x = (2 : F) * A x y
      exact congrArg (fun z => (2 : F) * z) (hA.apply x y)
    have hNZ : dot ((2 : F) • A) (p ell) (p r) ≠ 0 := by
      rcases hpair with hl | hl
      · rw [← hmass]
        exact hreg _ _ (hiW _ hl) (by simp) (by simp [hlen]; omega)
      · rw [← hmass']
        exact hreg _ _ (hiW _ hl) (by simp) (by simp [hlen]; omega)
    exact current_pair_rel hsym hp hei hbsoft hr hmass hmass' hNZ
  have hBd (Y : List ℕ) (hY : w = ell :: Y ∨ w = Y ++ [ell]) :
      m Y ≠ 0 ∧ dot ((2 : F) • A) (p ell) (mom p Y) = -(m Y) := by
    have hLenY : Y.length + 1 = w.length := by rcases hY with hy | hy <;> simp [hy]
    have hI : Y <:+: w := by
      rcases hY with hy | hy
      · rw [hy]; exact ⟨[ell], [], by simp⟩
      · rw [hy]; exact ⟨[], [ell], by simp⟩
    have he := hreg _ _ (hiW Y hI) (by omega) (by omega)
    refine ⟨he, ?_⟩
    have hmass := null_pair_mass A hA p ell j (hpNull ell hell) (hpNull j (hhardmem j hj))
    have htot : mom p (w ++ [j]) = 0 := by
      rw [← hWrot, ActualVectorCyclic283.mom_rotate, hcons]
    have hcons' : mom p Y = -(p ell + p j) := by
      apply eq_neg_of_add_eq_zero_left
      rw [mom_append, mom_singleton] at htot
      rcases hY with hy | hy
      · rw [hy, mom_cons] at htot
        simpa only [add_assoc, add_left_comm, add_comm] using htot
      · rw [hy, mom_append, mom_singleton] at htot
        simpa only [add_assoc] using htot
    have hneg_pair : mom p Y = -(mom p [ell,j]) := by simpa only [mom_cons, mom_nil, add_zero] using hcons'
    calc
      dot ((2 : F) • A) (p ell) (mom p Y) = -dot ((2 : F) • A) (p ell) (p j) := by
        rw [hcons', dot_neg_right, dot_add_right, CopySoftModel.double_momentum_coeff, hpNull ell hell,
          mul_zero, zero_add]
      _ = -(m Y) := by
        change _ = -dot A (mom p Y) (mom p Y)
        rw [hneg_pair, dot_neg_left, dot_neg_right, neg_neg, hmass]
  have hs := short_current_soft_rel hB hp hei hbsoft w hndw hMreg hPair
  have hfinal := root_numer_soft_rel hB hp hei hbsoft w hndw (by omega) hℓw hiw hs hBd
  exact (ringAt_iff ev).mp hfinal.2

#print axioms copySoft

end
end PionProjection.Contact
