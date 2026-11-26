import YMEYM.ActualSourceCutSpecialization203
import YMEYM.PhysicalSplitCutMass196
import YMEYM.ActualCvecSuffixResidue200
import YMEYM.ActualCvecNonsuffix201
import YMEYM.ActualCutVectorSource202
import YMEYM.PhysicalCutVectorSource205

set_option autoImplicit false
namespace YMEYM.HalfParentSourceRegular204
noncomputable section
open ChiralSoftRegular DiskKernelRows DiskShiftFamily CayleyTrees
open ActualSourceCutSpecialization203 PhysicalMassDictionary160
open ActualCutVectorSource202 CayleyPoleFactorization
variable {K : Type*} [Field K] [CharZero K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem endpoint_hard_word (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (W : List ℕ)
    (hW : W.Subperm (hardLabels n)) :
    W.map (DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n) =
      (W.map q).map atZero := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hh := List.mem_range'_1.mp (hW.subset hi)
  simp only [DiskSource.endpointLegN, Function.comp_def,
    if_pos (show 1 ≤ i ∧ i ≤ n - 2 by constructor <;> omega)]

private theorem endpoint_right_word (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : 4 ≤ n) (W : List ℕ)
    (hW : W.Subperm (hardLabels n)) :
    (W ++ [n - 1]).map
      (DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n) =
      (W.map q ++ [halfVec Q]).map atZero := by
  simp only [List.map_append, List.map_singleton]
  rw [endpoint_hard_word q Q n W hW, atZero_halfVec]
  congr 2
  rw [DiskSource.endpointLegN, if_neg (show ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) by omega)]
  simp only [true_or, ite_true]

private theorem endpoint_first (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : 4 ≤ n) :
    DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n 1 = atZero (q 1) := by
  simp [DiskSource.endpointLegN, show 1 ≤ n - 2 by omega]

private theorem series_right_word (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : 4 ≤ n) (W : List ℕ)
    (hW : W.Subperm (hardLabels n)) :
    (W ++ [n - 1]).map (legS q Q n) = W.map q ++ [halfVec Q] := by
  rw [List.map_append, List.map_singleton]
  have hm : W.map (legS q Q n) = W.map q := by
    apply List.map_congr_left
    intro i hi
    have hh := List.mem_range'_1.mp (hW.subset hi)
    exact if_pos (by constructor <;> omega)
  rw [hm]
  congr 2
  unfold legS
  rw [if_neg (show ¬(1 ≤ n - 1 ∧ n - 1 ≤ n - 2) by omega), if_pos (Or.inl rfl)]

private theorem halfParent_eq_halfVec (Q : ι → PowerSeries K) :
    ActualCvecSuffixResidue200.halfParent Q = halfVec Q := by
  funext i
  change (1 / 2 : K) • Q i = PowerSeries.C (1 / 2 : K) * Q i
  rw [PowerSeries.smul_eq_C_mul]

/-- All actual Cvec columns have the explicitly defined two-Cayley-factor
cut limit. The exclusions concern actual positional denominators only. -/
theorem actual_cvec_cut_vector_specializes (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (I : List ℕ)
    (hI2 : 2 ≤ I.length) (hsub : I.Subperm (hardLabels n))
    (hIodd : (I.length + 1) % 2 = 1)
    (hpos : ∀ beta ∈ columns n,
      (beta.drop (beta.length - I.length)).Perm I →
      PosGood G ((beta.drop (beta.length - I.length)).map q ++ [halfVec Q])
        (rotated (q 1) ((beta.take (beta.length - I.length)).map q)
          ((beta.drop (beta.length - I.length)).map q ++ [halfVec Q]) []))
    (hother : ∀ beta ∈ columns n,
      ¬ (beta.drop (beta.length - I.length)).Perm I →
      ∀ T : List ℕ, T.IsInfix (1 :: beta ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: beta ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      prop (Matrix.toBilin' G) ((T.map (legS q Q n)).map atZero) ≠ 0)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (I.map q ++ [halfVec Q]).sum
      (I.map q ++ [halfVec Q]).sum = PowerSeries.X * U) :
    ∀ beta ∈ columns n,
      CayleySoftRegular.Specializes
        (inclusion (PowerSeries.X * U) *
          DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n beta)
        (actualCutVector (Matrix.toBilin' G)
          (DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n) n I beta) := by
  intro beta hbeta
  have hbp : beta.Perm (hardLabels n) := List.mem_permutations'.mp hbeta
  by_cases hs : (beta.drop (beta.length - I.length)).Perm I
  · let tau := beta.drop (beta.length - I.length)
    let eta := beta.take (beta.length - I.length)
    have htp : tau.Perm I := hs
    have ht : tau.Subperm (hardLabels n) := hs.subperm.trans hsub
    have he : eta.Subperm (hardLabels n) := (List.take_sublist _ _).subperm.trans hbp.subperm
    have hsum : (tau.map q ++ [halfVec Q]).sum = (I.map q ++ [halfVec Q]).sum :=
      ((hs.map q).append_right [halfVec Q]).sum_eq
    have hlen : eta.length + tau.length = n - 3 := by
      have hb := hbp.length_eq
      have hh : (hardLabels n).length = n - 3 := List.length_range'
      have hsplit := congrArg List.length (List.take_append_drop (beta.length - I.length) beta)
      simp only [List.length_append] at hsplit
      change eta.length + tau.length = beta.length at hsplit
      omega
    have hw : (q 1 :: eta.map q ++ (tau.map q ++ [halfVec Q])).length % 2 = 1 := by
      have hh := Nat.even_iff.mp hn
      simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
      omega
    have hc := ActualCvecSuffixResidue200.cvec_suffix_cut_specializes G q Q n eta tau
      (by simpa only [halfParent_eq_halfVec, List.length_append, List.length_map,
        List.length_singleton, htp.length_eq] using hIodd)
      (by simp only [List.length_append, List.length_map, List.length_singleton];
          have hh := htp.length_eq; omega)
      (by simpa only [halfParent_eq_halfVec] using hw)
      (by simpa only [halfParent_eq_halfVec] using hpos beta hbeta hs) U hU
      (by simpa only [halfParent_eq_halfVec, hsum] using hcut)
    have hr := endpoint_right_word q Q n hn4 tau ht
    have hl := endpoint_hard_word q Q n eta he
    have hright := endpoint_right_word q Q n hn4 I hsub
    have hleft :
        (q 1 :: eta.map q ++ [(tau.map q ++ [halfVec Q]).sum]).map atZero =
        DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n 1 ::
          eta.map (DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n) ++
          [total ((I ++ [n - 1]).map
            (DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n))] := by
      rw [hsum, endpoint_first q Q n hn4, hl, hright]
      simp only [List.map_cons, List.map_append, List.map_nil, total]
      congr 2
      simpa only [List.map_append, List.map_singleton] using
        (zero_sum (I.map q ++ [halfVec Q])).symm
    simp only [halfParent_eq_halfVec] at hc
    rw [hleft, ← hr] at hc
    simpa only [eta, tau, List.take_append_drop, actualCutVector, if_pos hs,
      rightNumer, leftNumer] using hc
  · rw [actualCutVector, if_neg hs]
    have hprop : prop (metric G) (((I ++ [n - 1]).map (legS q Q n)).map lift) =
        inclusion (PowerSeries.X * U) := by
      rw [series_right_word q Q n hn4 I hsub, prop_lift, hcut]
    have hz := ActualCvecNonsuffix201.actual_equal_split_Cvec_nonsuffix_cut_zero
      G q Q n hn4 beta I hbeta (by intro he; simp [he] at hI2) hsub hs U hprop
      (hother beta hbeta hs)
    simpa only [hprop] using hz

/-- The actual polynomial-period source has no pole on a simple marked
half-parent cut. All premises are explicit kinematic and denominator data;
the actual column limits and their canonical cancellation are proved above. -/
theorem actual_source_half_parent_regular (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (I : List ℕ)
    (hI2 : 2 ≤ I.length) (hsub : I.Subperm (hardLabels n))
    (hIodd : (I.length + 1) % 2 = 1)
    (hpos : ∀ beta ∈ columns n,
      (beta.drop (beta.length - I.length)).Perm I →
      PosGood G ((beta.drop (beta.length - I.length)).map q ++ [halfVec Q])
        (rotated (q 1) ((beta.take (beta.length - I.length)).map q)
          ((beta.drop (beta.length - I.length)).map q ++ [halfVec Q]) []))
    (hother : ∀ beta ∈ columns n,
      ¬ (beta.drop (beta.length - I.length)).Perm I →
      ∀ T : List ℕ, T.IsInfix (1 :: beta ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: beta ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      prop (Matrix.toBilin' G) ((T.map (legS q Q n)).map atZero) ≠ 0)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hKnull : ∀ i, 1 ≤ i → i ≤ n - 2 →
      Matrix.toBilin' G (atZero (q i)) (atZero (q i)) = 0)
    (hPnull : Matrix.toBilin' G (atZero Q) (atZero Q) = 0)
    (hConserve : total (((1 :: hardLabels n).map q).map atZero) + atZero Q = 0)
    (hright : DiskAmputatedSine085.ProperRegular
      (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n)
      (I ++ [n - 1]))
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : seriesMetric G (I.map q ++ [halfVec Q]).sum
      (I.map q ++ [halfVec Q]).sum = PowerSeries.X * U) :
    ∃ A : PowerSeries K, sourceAlong G q Q n = inclusion A := by
  have hC := actual_cvec_cut_vector_specializes G q Q n hn hn4 I hI2 hsub hIodd
    hpos hother U hU hcut
  have hS := scaled_source_specializes G q Q n (inclusion (PowerSeries.X * U))
    (actualCutVector (Matrix.toBilin' G)
      (DiskSource.endpointLegN K (fun i => atZero (q i)) (atZero Q) n) n I) hC
  have hmass : prop (Matrix.toBilin' G)
      (I.map (fun i => atZero (q i)) ++ [(1 / 2 : K) • atZero Q]) = 0 := by
    have hz := congrArg PowerSeries.constantCoeff hcut
    rw [metric_zero] at hz
    have hm : (I.map q ++ [halfVec Q]).map atZero =
        I.map (fun i => atZero (q i)) ++ [(1 / 2 : K) • atZero Q] := by
      simp only [List.map_append, List.map_map, List.map_singleton,
        Function.comp_def, atZero_halfVec]
    have hs : atZero (I.map q ++ [halfVec Q]).sum =
        (I.map (fun i => atZero (q i)) ++ [(1 / 2 : K) • atZero Q]).sum := by
      rw [← zero_sum, hm]
    simpa only [prop, total, hs, map_mul, PowerSeries.constantCoeff_X, zero_mul] using hz
  have hz := PhysicalCutVectorSource205.physical_actual_cut_vector_source_zero
    (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n hn hn4 I hI2 hsub
    (by simpa only [List.length_append, List.length_singleton] using hIodd)
    hsymm hKnull hPnull (by simpa only [List.map_map, Function.comp_def] using hConserve)
    hmass hright
  rw [hz] at hS
  exact regular_of_scaled_zero _ U hU hS

end
end YMEYM.HalfParentSourceRegular204
