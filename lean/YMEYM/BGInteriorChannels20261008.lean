import YMEYM.BGFullCut167

/-! Interior marked intervals for the literal BG recursion. These statements
are independent of cyclicity and preserve the actual first-word order. -/
noncomputable section
namespace YMEYM.BGInteriorChannels20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

/-- In a nodup context word, a sublist with the marked labels has exactly
the marked order, even with exterior labels on both sides. -/
theorem unique_cut_sublist_context (X I Z T : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hT : T.Sublist (X ++ I ++ Z))
    (hp : T.Perm I) : T = I := by
  obtain ⟨T₁,T₂,rfl,h₁,h₂⟩ := List.sublist_append_iff.mp hT
  have hn : T₂ = [] := by
    by_contra hn
    let a := T₂.head hn
    have ht : a ∈ T₂ := List.head_mem hn
    have hz : a ∈ Z := h₂.mem ht
    have hi : a ∈ I := hp.mem_iff.mp (List.mem_append.mpr (Or.inr ht))
    exact (List.nodup_append.mp hA).2.2 a
      (List.mem_append.mpr (Or.inr hi)) a hz rfl
  subst T₂
  simp only [List.append_nil] at hp ⊢
  exact unique_cut_sublist_general X I T₁ (List.nodup_append.mp hA).1 h₁ hp

/-- A proper child without the full marked block has every sublist mass
regular, derived from the original all-other-mass hypothesis. -/
theorem regular_of_no_cut_context (s : ℕ → ℕ → PowerSeries K)
    (X I Z W : List ℕ) (hA : (X ++ I ++ Z).Nodup)
    (hW : W.Sublist (X ++ I ++ Z)) (hproper : W.length < (X ++ I ++ Z).length)
    (hno : ¬ I.Sublist W)
    (hother : ∀ T, T.Sublist (X ++ I ++ Z) → 2 ≤ T.length →
      T.length < (X ++ I ++ Z).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) : RegularOn (endpointTable s) W := by
  intro T hT h2
  apply hother T (hT.trans hW) h2 (lt_of_le_of_lt hT.length_le hproper)
  intro hp
  have he := unique_cut_sublist_context X I Z T hA (hT.trans hW) hp
  exact hno (he ▸ hT)

/-- Every full-cut child is an actual two-sided subcontext R++I++S. -/
theorem cut_sublist_context_shape (X I Z W : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hW : W.Sublist (X ++ I ++ Z))
    (hI : I.Sublist W) :
    ∃ R S, R.Sublist X ∧ S.Sublist Z ∧ W = R ++ I ++ S := by
  obtain ⟨P,S,rfl,hP,hS⟩ := List.sublist_append_iff.mp hW
  obtain ⟨I₁,I₂,he,h₁,h₂⟩ := List.sublist_append_iff.mp hI
  have hz : I₂ = [] := by
    by_contra hn
    let a := I₂.head hn
    have ha : a ∈ I₂ := List.head_mem hn
    have hi : a ∈ I := he ▸ List.mem_append.mpr (Or.inr ha)
    have hs : a ∈ Z := hS.mem (h₂.mem ha)
    exact (List.nodup_append.mp hA).2.2 a
      (List.mem_append.mpr (Or.inr hi)) a hs rfl
  subst I₂
  simp only [List.append_nil] at he
  have hIP : I.Sublist P := he ▸ h₁
  obtain ⟨R,hR,hPR⟩ := cut_sublist_suffix_shape X I P
    (List.nodup_append.mp hA).1 hP hIP
  exact ⟨R,S,hR,hS,by rw [hPR]⟩

/-- The exterior size is strictly smaller for any actual proper marked child. -/
theorem cut_sublist_context_strict (X I Z W : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hW : W.Sublist (X ++ I ++ Z))
    (hI : I.Sublist W) (hl : W.length < (X ++ I ++ Z).length) :
    ∃ R S, R.Sublist X ∧ S.Sublist Z ∧ W = R ++ I ++ S ∧
      R.length + S.length < X.length + Z.length := by
  obtain ⟨R,S,hR,hS,he⟩ := cut_sublist_context_shape X I Z W hA hW hI
  refine ⟨R,S,hR,hS,he,?_⟩
  rw [he] at hl
  simp only [List.length_append] at hl
  omega

/-- A marked nonempty list cannot be contained in two disjoint child lists. -/
theorem cut_not_in_two_disjoint (I P Q : List ℕ)
    (hI : I ≠ []) (hD : P.Disjoint Q) : ¬ (I.Sublist P ∧ I.Sublist Q) := by
  rintro ⟨hP,hQ⟩
  let a := I.head hI
  have ha : a ∈ I := List.head_mem hI
  exact List.disjoint_left.mp hD (hP.mem ha) (hQ.mem ha)

/-- A nodup concatenated partition has at most one cut-containing child. -/
theorem partition_unique_cut_child (I : List ℕ) (blocks : List (List ℕ))
    (hI : I ≠ []) (hA : blocks.flatten.Nodup) :
    blocks.Pairwise (fun P Q => ¬ (I.Sublist P ∧ I.Sublist Q)) := by
  have hd := (List.nodup_flatten.mp hA).2
  exact hd.imp (fun h => cut_not_in_two_disjoint I _ _ hI h)

theorem decomp2_unique_cut_child (X I Z : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI : I ≠ [])
    (a : List ℕ × List ℕ) (ha : a ∈ decomp2 (X ++ I ++ Z)) :
    [a.1,a.2].Pairwise (fun P Q => ¬ (I.Sublist P ∧ I.Sublist Q)) := by
  have he := (decomp2_spec _ _ ha).2.2
  apply partition_unique_cut_child I _ hI
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,he] using hA

theorem decomp3_unique_cut_child (X I Z : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI : I ≠ [])
    (a : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (X ++ I ++ Z)) :
    [a.1,a.2.1,a.2.2].Pairwise (fun P Q => ¬ (I.Sublist P ∧ I.Sublist Q)) := by
  have he := (decomp3_spec ha).2.2.2
  apply partition_unique_cut_child I _ hI
  have hn : (a.1 ++ a.2.1 ++ a.2.2).Nodup := by rw [he]; exact hA
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hn

theorem decomp4_unique_cut_child (X I Z : List ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hI : I ≠ [])
    (a : List ℕ × List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp4 (X ++ I ++ Z)) :
    [a.1,a.2.1,a.2.2.1,a.2.2.2].Pairwise (fun P Q => ¬ (I.Sublist P ∧ I.Sublist Q)) := by
  have he := (decomp4_spec ha).2.2.2.2
  apply partition_unique_cut_child I _ hI
  have hn : (a.1 ++ a.2.1 ++ a.2.2.1 ++ a.2.2.2).Nodup := by rw [he]; exact hA
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hn

/-- Same mass dictionary with exterior labels on BOTH sides of the node. -/
theorem mass_collapsed_context (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (R S : List ℕ) (hR : q ∉ R) (hS : q ∉ S) :
    sA (collapsedTable s₀ I q) (R ++ [q] ++ S) =
      sA s₀ (R ++ I ++ S) - sA s₀ I := by
  rw [mass_append, mass_collapsed_suffix s₀ I q R hR,
    mass_collapsed_external s₀ I q S hS,
    dot_collapsed_left_block s₀ I q R S hR hS, mass_append s₀ (R ++ I) S]
  ring

/-- Actual cubic source pairings transport through an interior node. -/
theorem dot_collapsed_context_left (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (R S B : List ℕ) (hR : q ∉ R) (hS : q ∉ S) (hB : q ∉ B) :
    kdot (collapsedTable s₀ I q) (R ++ [q] ++ S) B =
      kdot s₀ (R ++ I ++ S) B := by
  rw [dot_append_left, dot_collapsed_left_block s₀ I q R B hR hB,
    dot_collapsed_external s₀ I q S B hS hB]
  simp only [dot_append_left]

theorem dot_collapsed_context_right (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (R S B : List ℕ) (hR : q ∉ R) (hS : q ∉ S) (hB : q ∉ B) :
    kdot (collapsedTable s₀ I q) B (R ++ [q] ++ S) =
      kdot s₀ B (R ++ I ++ S) := by
  rw [dot_comm, dot_collapsed_context_left s₀ I q R S B hR hS hB, dot_comm]

theorem mass_collapsed_context_at_cut (s : ℕ → ℕ → PowerSeries K)
    (I : List ℕ) (q : ℕ) (R S : List ℕ) (hR : q ∉ R) (hS : q ∉ S)
    (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U)) :
    sA (collapsedTable (endpointTable s) I q) (R ++ [q] ++ S) =
      sA (endpointTable s) (R ++ I ++ S) := by
  rw [mass_collapsed_context (endpointTable s) I q R S hR hS,
    cut_mass_endpoint_zero s I U hcut,sub_zero]

end YMEYM.BGInteriorChannels20261008
