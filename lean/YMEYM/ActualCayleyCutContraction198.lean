import YMEYM.CayleyArbitraryLabelBAS195
import YMEYM.ActualPeriodCutSlice183
import YMEYM.CanonicalPeriodCutContraction197

/-!
Canonical interval-cut contraction of the actual Cayley right numerator.
The finite linear algebra below turns the arbitrary-label Cayley BG expansion
into a sum of fixed-second-word actual BG contractions.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.ActualCayleyCutContraction198

open DiskPeriodBG DiskKernelRows DiskActualPeriodSpecialization
open ActualCayleyBAS156 CayleyArbitraryLabelBAS195
open PhysicalMassDictionary160 DiskAmputatedSine085

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def sliceFunctional (n : ℕ) (s : ℕ → ℕ → K)
    (I eta : List ℕ) (N : List ℕ → K) : K :=
  ((I.permutations').map fun τ =>
      K3row n s (eta ++ τ) * N (τ ++ [n - 1])).sum +
    (1 / 6 : K) * ((columns n).map fun β =>
      K1row n s β * ((I.permutations').map fun τ =>
        actualPeriod K n s β (eta ++ τ) * N (τ ++ [n - 1])).sum).sum

private theorem sliceFunctional_congr (n : ℕ) (s : ℕ → ℕ → K)
    (I eta : List ℕ) (N M : List ℕ → K)
    (h : ∀ τ ∈ I.permutations', N (τ ++ [n - 1]) = M (τ ++ [n - 1])) :
    sliceFunctional n s I eta N = sliceFunctional n s I eta M := by
  unfold sliceFunctional
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro τ hτ
    rw [h τ hτ]
  · congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro β _
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro τ hτ
    rw [h τ hτ]

private theorem sliceFunctional_add (n : ℕ) (s : ℕ → ℕ → K)
    (I eta : List ℕ) (N M : List ℕ → K) :
    sliceFunctional n s I eta (fun R => N R + M R) =
      sliceFunctional n s I eta N + sliceFunctional n s I eta M := by
  unfold sliceFunctional
  simp only [mul_add, List.sum_map_add]
  ring

private theorem sliceFunctional_scale (n : ℕ) (s : ℕ → ℕ → K)
    (I eta : List ℕ) (c : K) (N : List ℕ → K) :
    sliceFunctional n s I eta (fun R => c * N R) =
      c * sliceFunctional n s I eta N := by
  unfold sliceFunctional
  simp only [show ∀ (a b : K), a * (c * b) = c * (a * b) from by intros; ring,
    List.sum_map_mul_left]
  ring

private theorem sliceFunctional_sum {α : Type*} (n : ℕ) (s : ℕ → ℕ → K)
    (I eta : List ℕ) (L : List α) (c : α → K)
    (N : α → List ℕ → K) :
    sliceFunctional n s I eta (fun R => (L.map fun x => c x * N x R).sum) =
      (L.map fun x => c x * sliceFunctional n s I eta (N x)).sum := by
  induction L with
  | nil => simp [sliceFunctional]
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, sliceFunctional_add,
      sliceFunctional_scale, ih]

variable {V : Type*} [AddCommGroup V] [Module K V]

private theorem cayley_slice_zero_of_BG
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (n : ℕ) (I eta : List ℕ) (b : ℕ)
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : (I ++ [n - 1]).Nodup)
    (h3 : 3 ≤ (I ++ [n - 1]).length)
    (ho : (I ++ [n - 1]).length % 2 = 1)
    (hb : b ∈ I ++ [n - 1]) (ha : n - 1 ∈ I ++ [n - 1])
    (hab : n - 1 ≠ b)
    (hnull : ∀ i ∈ I ++ [n - 1], B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B ((I ++ [n - 1]).map k) = 0)
    (hodd : ∀ T : List V, T.Subperm ((I ++ [n - 1]).map k) →
      3 ≤ T.length → T.length < (I ++ [n - 1]).length →
      T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0)
    (hregular : ProperRegular (pairTable B k) (I ++ [n - 1]))
    (hBG : ∀ γ ∈ (middle (I ++ [n - 1]) b (n - 1)).permutations',
      sliceFunctional n (pairTable B k) I eta
        (fun R => (numer (pairTable B k) R ((n - 1) :: γ ++ [b])).1) = 0) :
    sliceFunctional n (pairTable B k) I eta
      (fun R => CayleyTrees.numer B (R.map k)) = 0 := by
  let H := I ++ [n - 1]
  let s := pairTable B k
  have hpoint : ∀ τ ∈ I.permutations',
      CayleyTrees.numer B ((τ ++ [n - 1]).map k) =
        bgCombination B k s H b (n - 1) (τ ++ [n - 1]) := by
    intro τ hτ
    have hp : (τ ++ [n - 1]).Perm H :=
      (List.mem_permutations'.mp hτ).append_right [n - 1]
    exact actual_cayley_BG_expansion_arbitrary_labels B k H b (n - 1)
      hsymm hnd h3 ho hb ha hab hnull hprop hodd hregular
      (τ ++ [n - 1]) hp
  rw [sliceFunctional_congr n s I eta
    (fun R => CayleyTrees.numer B (R.map k))
    (bgCombination B k s H b (n - 1)) hpoint]
  change sliceFunctional n s I eta
    (fun R => (((middle H b (n - 1)).permutations').map fun γ =>
      cayleyCoefficient B k s H b (n - 1) γ *
        (numer s R ((n - 1) :: γ ++ [b])).1).sum) = 0
  rw [sliceFunctional_sum n s I eta (middle H b (n - 1)).permutations'
    (cayleyCoefficient B k s H b (n - 1))
    (fun γ R => (numer s R ((n - 1) :: γ ++ [b])).1)]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hz
  rw [hBG γ hγ, mul_zero]

/-- Canonical interval-cut contraction of the actual Cayley right numerator.
The right word `I ++ [n-1]` is on shell and regular in the precise domain of
the arbitrary-label 195 expansion. No fixed disk-source label positions are
needed for the Cayley numerator. -/
theorem actual_cayley_cut_contraction
    (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (I eta : List ℕ) (hI2 : 2 ≤ I.length)
    (hsub : I.Subperm (hardLabels n))
    (heta : eta.Perm ((hardLabels n).diff I))
    (hsymm : ∀ v w, B v w = B w v)
    (hnd : (I ++ [n - 1]).Nodup)
    (ho : (I ++ [n - 1]).length % 2 = 1)
    (hnull : ∀ i ∈ I ++ [n - 1], B (k i) (k i) = 0)
    (hprop : CayleyTrees.prop B ((I ++ [n - 1]).map k) = 0)
    (hodd : ∀ T : List V, T.Subperm ((I ++ [n - 1]).map k) →
      3 ≤ T.length → T.length < (I ++ [n - 1]).length →
      T.length % 2 = 1 → CayleyTrees.prop B T ≠ 0)
    (hregular : ProperRegular (pairTable B k) (I ++ [n - 1]))
    (hfull : sA (pairTable B k) (1 :: hardLabels n ++ [n - 1]) = 0) :
    let s := pairTable B k
    ((I.permutations').map fun τ =>
      K3row n s (eta ++ τ) *
        CayleyTrees.numer B ((τ ++ [n - 1]).map k)).sum +
    (1 / 6 : K) * ((columns n).map fun β =>
      K1row n s β * ((I.permutations').map fun τ =>
        actualPeriod K n s β (eta ++ τ) *
          CayleyTrees.numer B ((τ ++ [n - 1]).map k)).sum).sum = 0 := by
  dsimp only
  change sliceFunctional n (pairTable B k) I eta
    (fun R => CayleyTrees.numer B (R.map k)) = 0
  have hInd : I.Nodup := hnd.sublist (List.sublist_append_left I [n - 1])
  have hI : I ≠ [] := by
    intro he
    simp [he] at hI2
  have h3 : 3 ≤ (I ++ [n - 1]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have ha : n - 1 ∈ I ++ [n - 1] := by simp
  have hcut : sA (pairTable B k) (I ++ [n - 1]) = 0 := by
    rw [mass_pairTable B k hsymm (I ++ [n - 1]) hnull]
    exact hprop
  cases I with
  | nil => exact (hI rfl).elim
  | cons b U =>
    have hb : b ∈ (b :: U) ++ [n - 1] := by simp
    have hnot : b ∉ U ++ [n - 1] :=
      (List.nodup_cons.mp hnd).1
    have hab : n - 1 ≠ b := by
      intro he
      exact hnot (by simp [he])
    apply cayley_slice_zero_of_BG B k n (b :: U) eta b
      hsymm hnd h3 ho hb ha hab hnull hprop hodd hregular
    intro γ hγ
    have hγp : γ.Perm (middle ((b :: U) ++ [n - 1]) b (n - 1)) :=
      List.mem_permutations'.mp hγ
    have hae : n - 1 ∈ (((b :: U) ++ [n - 1]).erase b) :=
      (hnd.mem_erase_iff).mpr ⟨hab, ha⟩
    have hbasis : (b :: (n - 1) :: γ).Perm ((b :: U) ++ [n - 1]) :=
      ((hγp.cons (n - 1)).cons b).trans
        (((List.perm_cons_erase hae).symm.cons b).trans
          (List.perm_cons_erase hb).symm)
    have hrot : ((n - 1) :: γ ++ [b]).Perm (b :: (n - 1) :: γ) := by
      simpa only [List.cons_append, List.singleton_append, List.nil_append] using
        (List.perm_append_comm (l₁ := (n - 1) :: γ) (l₂ := [b]))
    have hJ : ((n - 1) :: γ ++ [b]).Perm ((b :: U) ++ [n - 1]) :=
      hrot.trans hbasis
    have hzero := CanonicalPeriodCutContraction197.canonical_BG_cut_contraction
      (pairTable B k) n hn hn4 (b :: U) ((n - 1) :: γ ++ [b]) eta
      hInd hI hsub hJ heta hfull hcut hregular
    change sliceFunctional n (pairTable B k) (b :: U) eta
      (fun R => (numer (pairTable B k) R ((n - 1) :: γ ++ [b])).1) = 0 at hzero
    exact hzero

end
end YMEYM.ActualCayleyCutContraction198
