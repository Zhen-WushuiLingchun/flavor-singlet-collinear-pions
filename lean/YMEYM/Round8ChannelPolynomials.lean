import YMEYM.Round8CutChart
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! Separation of distinct planar channels by four supported null momenta. -/
set_option autoImplicit false

namespace PionProjection.Residues
noncomputable section

open YMEYM Matrix TensorGenerators275 MvPolynomial

private def oppositePair : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

private theorem oppositePair_symm : oppositePair.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem oppositePair_dot (x y : Fin 2 → ℚ) :
    dot oppositePair x y = x 0 * y 1 + x 1 * y 0 := by
  simp [dot, dotProduct, Matrix.mulVec, Fin.sum_univ_two, oppositePair]

private def indicator (r x : ℕ) : ℚ := if x = r then 1 else 0

private def pairedMom (a b c d r : ℕ) : Fin 2 → ℚ :=
  ![indicator a r - indicator c r, indicator b r - indicator d r]

private theorem pairedMom_null {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (r : ℕ) :
    dot oppositePair (pairedMom a b c d r) (pairedMom a b c d r) = 0 := by
  rw [oppositePair_dot]
  by_cases ha : r = a
  · subst r; simp [pairedMom, indicator, hab, hac, had]
  by_cases hb : r = b
  · subst r; simp [pairedMom, indicator, hab.symm, hbc, hbd]
  by_cases hc : r = c
  · subst r; simp [pairedMom, indicator, hac.symm, hbc.symm, hcd]
  by_cases hd : r = d
  · subst r; simp [pairedMom, indicator, had.symm, hbd.symm, hcd.symm]
  simp [pairedMom, indicator, ha, hb, hc, hd]

private theorem indicator_sum (r : ℕ) (X : List ℕ) (hX : X.Nodup) :
    (X.map (indicator r)).sum = if r ∈ X then 1 else 0 := by
  induction X with
  | nil => simp
  | cons a X ih =>
    have hn := List.nodup_cons.mp hX
    by_cases h : a = r
    · subst a; simp [indicator, ih hn.2, hn.1]
    · simp [indicator, ih hn.2, h, Ne.symm h]

private theorem mom_apply (k : ℕ → Fin 2 → ℚ) (X : List ℕ) (f : Fin 2) :
    mom k X f = (X.map (fun r => k r f)).sum := by
  induction X with
  | nil => rfl
  | cons a X ih => simp [mom_cons, ih]

private theorem sum_sub (f g : ℕ → ℚ) (X : List ℕ) :
    (X.map (fun r => f r - g r)).sum = (X.map f).sum - (X.map g).sum := by
  induction X with
  | nil => simp
  | cons r X ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem pairedMom_sum (a b c d : ℕ) (X : List ℕ) (hX : X.Nodup) :
    mom (pairedMom a b c d) X =
      ![(if a ∈ X then 1 else 0) - (if c ∈ X then 1 else 0),
        (if b ∈ X then 1 else 0) - (if d ∈ X then 1 else 0)] := by
  funext e
  fin_cases e <;> rw [mom_apply] <;> simp [pairedMom, sum_sub, indicator_sum, hX]

structure ChannelWord (n : ℕ) (X : List ℕ) : Prop where
  nodup : X.Nodup
  live : ∀ r ∈ X, 1 ≤ r ∧ r ≤ n
  firstSide : 2 ≤ X.length
  secondSide : X.length + 2 ≤ n

private def outside (n : ℕ) (I : List ℕ) : Finset ℕ := Finset.Icc 1 n \ I.toFinset

private theorem listFinset_subset {n : ℕ} {X : List ℕ} (hX : ChannelWord n X) :
    X.toFinset ⊆ Finset.Icc 1 n :=
  fun x hx => Finset.mem_Icc.mpr (hX.live x (List.mem_toFinset.mp hx))

private theorem card_inside {n : ℕ} {X : List ℕ} (hX : ChannelWord n X) : 1 < X.toFinset.card := by
  rw [List.toFinset_card_of_nodup hX.nodup]
  exact hX.firstSide

private theorem card_outside {n : ℕ} {X : List ℕ} (hX : ChannelWord n X) : 1 < (outside n X).card := by
  rw [outside, Finset.card_sdiff_of_subset (listFinset_subset hX), Nat.card_Icc,
    List.toFinset_card_of_nodup hX.nodup]
  have := hX.secondSide
  omega

private theorem exists_other {X : Finset ℕ} (hX : 1 < X.card) (r : ℕ) : ∃ x ∈ X, r ≠ x := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hX
  by_cases h : r = x
  · exact ⟨y, hy, h.trans_ne hxy⟩
  · exact ⟨x, hx, h⟩

private theorem channel_separator {n : ℕ} {I : List ℕ} (hI : ChannelWord n I)
    {a c : ℕ} (ha : a ∈ I) (hc : c ∈ outside n I) :
    ∃ k : ℕ → Fin 2 → ℚ,
      pointEval n oppositePair k (channelPoly n I) = 2 ∧
      ∀ J, ChannelWord n J → (a ∈ J ↔ c ∈ J) → pointEval n oppositePair k (channelPoly n J) = 0 := by
  obtain ⟨b, hb, hab⟩ := exists_other (card_inside hI) a
  obtain ⟨d, hd, hcd⟩ := exists_other (card_outside hI) c
  have hb' := List.mem_toFinset.mp hb
  have hc' := Finset.mem_sdiff.mp hc
  have hd' := Finset.mem_sdiff.mp hd
  have hcn : c ∉ I := fun h => hc'.2 (List.mem_toFinset.mpr h)
  have hdn : d ∉ I := fun h => hd'.2 (List.mem_toFinset.mpr h)
  have hac : a ≠ c := fun h => hcn (h ▸ ha)
  have had : a ≠ d := fun h => hdn (h ▸ ha)
  have hbc : b ≠ c := fun h => hcn (h ▸ hb')
  have hbd : b ≠ d := fun h => hdn (h ▸ hb')
  let k := pairedMom a b c d
  have hn : 4 ≤ n := by have := hI.firstSide; have := hI.secondSide; omega
  have hNull : ∀ r, 1 ≤ r → r ≤ n → dot oppositePair (k r) (k r) = 0 :=
    fun r _ _ => pairedMom_null hab hac had hbc hbd hcd r
  have haN : a ∈ List.range' 1 n := by
    have := hI.live a ha
    rw [List.mem_range'_1]
    omega
  have hbN : b ∈ List.range' 1 n := by
    have := hI.live b hb'
    rw [List.mem_range'_1]
    omega
  have hcN : c ∈ List.range' 1 n := by
    have := Finset.mem_Icc.mp hc'.1
    rw [List.mem_range'_1]
    omega
  have hdN : d ∈ List.range' 1 n := by
    have := Finset.mem_Icc.mp hd'.1
    rw [List.mem_range'_1]
    omega
  have hCons : mom k (List.range' 1 n) = 0 := by
    rw [show k = pairedMom a b c d from rfl, pairedMom_sum _ _ _ _ _ List.nodup_range']
    ext e
    fin_cases e <;> simp [haN, hbN, hcN, hdN]
  have hEval {X : List ℕ} (hX : ChannelWord n X) :
      pointEval n oppositePair k (channelPoly n X) = dot oppositePair (mom k X) (mom k X) :=
    eval_channelPoly hn oppositePair k oppositePair_symm hNull hCons X hX.live
  refine ⟨k, ?_, ?_⟩
  · rw [hEval hI, oppositePair_dot, show k = _ from rfl, pairedMom_sum _ _ _ _ _ hI.nodup]
    norm_num [ha, hb', hcn, hdn]
  · intro J hJ hsame
    rw [hEval hJ, oppositePair_dot, show k = _ from rfl, pairedMom_sum _ _ _ _ _ hJ.nodup]
    by_cases h : a ∈ J
    · simp [h, hsame.mp h]
    · simp [h, mt hsame.mpr h]

theorem channelPoly_ne_zero {n : ℕ} {I : List ℕ} (hI : ChannelWord n I) : channelPoly n I ≠ 0 := by
  obtain ⟨a, ha, _, _, _⟩ := Finset.one_lt_card.mp (card_inside hI)
  obtain ⟨c, hc, _, _, _⟩ := Finset.one_lt_card.mp (card_outside hI)
  obtain ⟨k, hk, _⟩ := channel_separator hI (List.mem_toFinset.mp ha) hc
  intro h
  rw [h, map_zero] at hk
  norm_num at hk

theorem channel_ne_zero (n : ℕ) (I : List ℕ) (hI : I.Nodup) (hR : ∀ r ∈ I, 1 ≤ r ∧ r ≤ n)
    (hL : 2 ≤ I.length) (hN : I.length + 2 ≤ n) :
    CayleyTrees.prop (Matrix.toBilin' (PionProjection.gram n)) (I.map (q n)) ≠ 0 := by
  rw [← channelPoly_generic]
  intro h
  apply channelPoly_ne_zero ⟨hI, hR, hL, hN⟩
  apply IsFractionRing.injective (Base n) (Func n)
  simpa using h

private theorem chart_const_sum (n : ℕ) (X : List ℕ) (r : Axis n) :
    ((X.map (Contact.chartLeg (Base n) n)).sum) r =
      C (((X.map (Contact.chartLeg ℚ n)).sum) r) := by
  induction X with
  | nil => simp
  | cons a X ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, map_add, ih]
    congr 1
    simp only [Contact.chartLeg]
    split_ifs <;> simp

private theorem smallS_degree (n : ℕ) (r s : Axis n) : (smallS n r s).totalDegree ≤ 1 := by
  unfold smallS
  split_ifs with h
  · rw [totalDegree_neg]
    exact totalDegree_finsetSum_le (fun _ _ => le_of_eq (totalDegree_X _))
  · apply totalDegree_finsetSum_le
    intro e _
    split_ifs <;> simp

theorem channel_degree_le (n : ℕ) (I : List ℕ) : (channelPoly n I).totalDegree ≤ 1 := by
  unfold channelPoly Contact.twicePair
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro r _
  apply totalDegree_finsetSum_le
  intro s _
  rw [chart_const_sum, chart_const_sum]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using smallS_degree n r s)

theorem channel_coeff_zero (n : ℕ) (I : List ℕ) : (channelPoly n I).coeff 0 = 0 := by
  have hs (r s : Axis n) : constantCoeff (smallS n r s) = 0 := by
    unfold smallS
    split_ifs with h
    · simp
    · rw [map_sum]
      apply Finset.sum_eq_zero
      intro e _
      split_ifs <;> simp
  change constantCoeff (channelPoly n I) = 0
  simp [channelPoly, Contact.twicePair, hs]

theorem channelPoly_irreducible {n : ℕ} {I : List ℕ} (hI : ChannelWord n I) :
    Irreducible (channelPoly n I) := by
  have hle := channel_degree_le n I
  have hzero : (channelPoly n I).totalDegree ≠ 0 := by
    intro h
    have hp := totalDegree_eq_zero_iff_eq_C.mp h
    exact channelPoly_ne_zero hI (by simpa only [channel_coeff_zero, C_0] using hp)
  exact irreducible_of_totalDegree_eq_one (by omega) (fun x _ => isUnit_iff_ne_zero.mpr (by
    intro h; subst x
    have hall : ∀ d, (channelPoly n I).coeff d = 0 := fun d => zero_dvd_iff.mp (‹∀ i, (0 : ℚ) ∣ _› d)
    exact channelPoly_ne_zero hI (MvPolynomial.ext _ _ (by simpa using hall))))

private theorem same_class_across {U S T : Finset ℕ} (hS : S ⊆ U) (hT : T ⊆ U)
    (hnS : S.Nonempty) (hnO : (U \ S).Nonempty) (hne : S ≠ T) (hnc : S ≠ U \ T) :
    ∃ a ∈ S, ∃ c ∈ U \ S, (a ∈ T ↔ c ∈ T) := by
  by_contra h
  have hdiff a (ha : a ∈ S) c (hc : c ∈ U \ S) : ¬(a ∈ T ↔ c ∈ T) :=
    fun hh => h ⟨a, ha, c, hc, hh⟩
  obtain ⟨a, ha⟩ := hnS
  obtain ⟨c, hc⟩ := hnO
  by_cases ht : a ∈ T
  · have hcT : c ∉ T := fun hct => hdiff a ha c hc (iff_of_true ht hct)
    apply hne
    ext r
    constructor
    · intro hr
      by_contra hrt
      exact hdiff r hr c hc (iff_of_false hrt hcT)
    · intro hr
      by_contra hrs
      exact hdiff a ha r (Finset.mem_sdiff.mpr ⟨hT hr, hrs⟩) (iff_of_true ht hr)
  · have hcT : c ∈ T := by
      by_contra hct
      exact hdiff a ha c hc (iff_of_false ht hct)
    apply hnc
    ext r
    constructor
    · intro hr
      exact Finset.mem_sdiff.mpr ⟨hS hr, fun hrt => hdiff r hr c hc (iff_of_true hrt hcT)⟩
    · intro hr
      obtain ⟨hrU, hrt⟩ := Finset.mem_sdiff.mp hr
      by_contra hrs
      exact hdiff a ha r (Finset.mem_sdiff.mpr ⟨hrU, hrs⟩) (iff_of_false ht hrt)

theorem distinctChannelsContract : DistinctChannelsContract := by
  intro n I J _ hNdI hRi hLi hNi hNdJ hRj hLj hNj hne hcomp
  have hI : ChannelWord n I := ⟨hNdI, hRi, hLi, hNi⟩
  have hJ : ChannelWord n J := ⟨hNdJ, hRj, hLj, hNj⟩
  obtain ⟨a, ha, c, hc, hcls⟩ := same_class_across (listFinset_subset hI) (listFinset_subset hJ)
    (Finset.card_pos.mp (by have := card_inside hI; omega))
    (show (outside n I).Nonempty from Finset.card_pos.mp (by have := card_outside hI; omega)) hne hcomp
  obtain ⟨k, hk, hkj⟩ := channel_separator hI (List.mem_toFinset.mp ha) hc
  have hz := hkj J hJ (by simpa only [List.mem_toFinset] using hcls)
  refine ⟨channelPoly n I, channelPoly n J, channelPoly_generic n I, channelPoly_generic n J, ?_⟩
  apply IsRelPrime.symm
  apply (channelPoly_irreducible hJ).isRelPrime_iff_not_dvd.mpr
  rintro ⟨f, hf⟩
  rw [hf, map_mul, hz, zero_mul] at hk
  norm_num at hk

end
end PionProjection.Residues
