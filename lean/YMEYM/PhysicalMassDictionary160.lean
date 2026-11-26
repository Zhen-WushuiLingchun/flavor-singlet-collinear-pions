import YMEYM.CayleyBoundarySpecialization159

set_option autoImplicit false
namespace YMEYM.PhysicalMassDictionary160
noncomputable section
open CayleyTrees DiskPeriodBG DiskAmputatedSine085
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

def pairTable (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) : ℕ → ℕ → K :=
  fun i j => 2 * B (k i) (k j)

omit [CharZero K] in
theorem sp_pairTable (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hs : ∀ v w, B v w = B w v) (i j : ℕ) :
    sp (pairTable B k) i j = 2 * B (k i) (k j) := by
  unfold sp pairTable
  split
  · rfl
  · rw [hs (k j) (k i)]

omit [CharZero K] in
theorem mass_pairTable (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hs : ∀ v w, B v w = B w v) (A : List ℕ)
    (hn : ∀ i ∈ A, B (k i) (k i) = 0) :
    sA (pairTable B k) A = CayleyTrees.prop B (A.map k) := by
  induction A with
  | nil => simp [sA,CayleyTrees.prop,total]
  | cons i A ih =>
    have hi := hn i List.mem_cons_self
    have ht := ih (fun j hj => hn j (List.mem_cons_of_mem i hj))
    have hc : ((A.map fun j => sp (pairTable B k) i j).sum) =
        2 * B (k i) (total (A.map k)) := by
      simp only [sp_pairTable B k hs, total, map_list_sum, List.map_map,
        Function.comp_def, List.sum_map_mul_left]
    rw [sA,hc,ht]
    simp only [CayleyTrees.prop,total,List.map_cons,List.sum_cons,map_add,LinearMap.add_apply]
    rw [hi,hs ((A.map k).sum) (k i)]
    ring

omit [CharZero K] in
theorem mass_congr_on (s t : ℕ → ℕ → K) (A : List ℕ)
    (hp : ∀ i ∈ A, ∀ j ∈ A, sp s i j = sp t i j) : sA s A = sA t A := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    rw [sA,sA,ih (fun a ha b hb => hp a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb))]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact hp i List.mem_cons_self j (List.mem_cons_of_mem i hj)

theorem mass_mandelstam_hard (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (P : V)
    (hs : ∀ v w, B v w = B w v) (n : ℕ) (A : List ℕ)
    (hb : ∀ i ∈ A, 1 ≤ i ∧ i ≤ n-2)
    (hn : ∀ i ∈ A, B (k i) (k i) = 0) :
    sA (DiskSource.mandelstam B k P n) A = CayleyTrees.prop B (A.map k) := by
  rw [← mass_pairTable B k hs A hn]
  apply mass_congr_on
  intro i hi j hj
  unfold sp
  split <;> simp [DiskSource.mandelstam,DiskSource.endpointLegN,hb i hi,hb j hj,pairTable]

theorem gram_proper_odd_words (H : List ℕ) (s : ℕ → ℕ → K)
    (hH : H.Nodup) (hr : ProperRegular s H) :
    ∀ T : List (FiniteGramRealization158.Label H → K),
      T.Subperm (H.map (FiniteGramRealization158.letter H)) →
      3 ≤ T.length → T.length < H.length → T.length % 2 = 1 →
      CayleyTrees.prop (FiniteGramRealization158.metric H s) T ≠ 0 := by
  intro T hT h3 hlen _
  obtain ⟨D,hTD,hD⟩ := hT
  obtain ⟨L,hL,hmap⟩ := List.sublist_map_iff.mp hD
  have hp : T.Perm (L.map (FiniteGramRealization158.letter H)) := by
    simpa [hmap] using hTD.symm
  have hl := hp.length_eq
  simp only [List.length_map] at hl
  have he : CayleyTrees.prop (FiniteGramRealization158.metric H s) T =
      CayleyTrees.prop (FiniteGramRealization158.metric H s)
        (L.map (FiniteGramRealization158.letter H)) := by
    unfold CayleyTrees.prop total
    rw [hp.sum_eq]
  rw [he,FiniteGramRealization158.prop_eq_mass H s L (hH.sublist hL)
    (fun i hi => hL.subset hi)]
  exact hr L hL (by omega) L (List.Sublist.refl L) (by omega)

theorem gram_mandelstam_mass_hard (H : List ℕ) (s : ℕ → ℕ → K)
    (P : FiniteGramRealization158.Label H → K) (n : ℕ) (A : List ℕ)
    (hA : A.Nodup) (hAH : ∀ i ∈ A, i ∈ H)
    (hb : ∀ i ∈ A, 1 ≤ i ∧ i ≤ n-2) :
    sA (DiskSource.mandelstam (FiniteGramRealization158.metric H s)
      (FiniteGramRealization158.letter H) P n) A = sA s A := by
  rw [mass_mandelstam_hard _ _ P (FiniteGramRealization158.metric_symmetric H s) n A hb
    (fun i _ => FiniteGramRealization158.letter_null H s i)]
  exact FiniteGramRealization158.prop_eq_mass H s A hA hAH

theorem gram_mandelstam_proper (H : List ℕ) (s : ℕ → ℕ → K)
    (P : FiniteGramRealization158.Label H → K) (n : ℕ)
    (hH : H.Nodup) (hb : ∀ i ∈ H, 1 ≤ i ∧ i ≤ n-2)
    (hr : ProperRegular s H) :
    ProperRegular (DiskSource.mandelstam (FiniteGramRealization158.metric H s)
      (FiniteGramRealization158.letter H) P n) H := by
  intro U hU hlen T hT hT2
  have hTH := hT.trans hU
  rw [gram_mandelstam_mass_hard H s P n T (hH.sublist hTH)
    (fun i hi => hTH.subset hi) (fun i hi => hb i (hTH.subset hi))]
  exact hr U hU hlen T hT hT2

end
end YMEYM.PhysicalMassDictionary160

