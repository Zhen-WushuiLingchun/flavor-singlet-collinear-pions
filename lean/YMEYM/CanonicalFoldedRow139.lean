import YMEYM.CanonicalSuffixSupport139
import YMEYM.CanonicalIntervalPhase133
import YMEYM.FoldedRowCoefficient136

set_option autoImplicit false
namespace YMEYM.CanonicalFoldedRow139
open DiskKernelRows CanonicalRowSupport132 CanonicalIntervalPhase133
open CanonicalSuffixSupport139 CayleyRowIdentity

theorem interval_nodup (u v : ℕ) : (interval u v).Nodup := List.nodup_range'

theorem interval_cut (u l v : ℕ) (hul : u ≤ l) (hlv : l ≤ v) :
    (innerLow u l, l, (innerHigh l v).reverse) ∈ cuts1 (interval u v) := by
  apply mem_cuts1.mpr
  simpa only [List.singleton_append, List.append_assoc] using
    (interval_split u l v hul hlv).symm

theorem interval_cut_unique (u v : ℕ) (c : List ℕ × ℕ × List ℕ)
    (hc : c ∈ cuts1 (interval u v)) :
    u ≤ c.2.1 ∧ c.2.1 ≤ v ∧
      c = (innerLow u c.2.1, c.2.1, (innerHigh c.2.1 v).reverse) := by
  have hm := cut_middle_mem hc
  simp only [interval, List.mem_range'_1] at hm
  have hul : u ≤ c.2.1 := hm.1
  have hlv : c.2.1 ≤ v := by omega
  exact ⟨hul, hlv, cuts1_middle_inj _ (interval_nodup u v) c hc _
    (interval_cut u c.2.1 v hul hlv) rfl⟩

theorem outer_inner_disjoint (n u l v : ℕ) (hu : 2 ≤ u) (hul : u ≤ l)
    (hlv : l ≤ v) (_hv : v ≤ n - 2) :
    ∀ x ∈ outerLow u ++ outerHigh n v, x ∉ innerLow u l ++ innerHigh l v := by
  intro x hx hi
  simp only [outerLow, outerHigh, innerLow, innerHigh, List.mem_append,
    List.mem_reverse, List.mem_range'_1] at hx hi
  rcases hx with hx | hx <;> rcases hi with hi | hi <;> omega

theorem supported_interval_suffix (n u l v : ℕ) (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (β τ : List ℕ) (hβ : β ⊆ outerLow u ++ outerHigh n v)
    (hτ : τ.Perm (interval u v)) (ht : (l, β ++ τ) ∈ terms n) :
    u ≤ l ∧ l ≤ v ∧ ∃ P ∈ shuffles (innerLow u l) (innerHigh l v), τ = P ++ [l] := by
  obtain ⟨_, σ, hσ, heq⟩ := (mem_terms_iff n l (β ++ τ)).mp ht
  have hne : τ ≠ [] := by
    intro he
    have hh := hτ.length_eq
    simp only [he, List.length_nil, interval, List.length_range'] at hh
    omega
  have hlτ : l ∈ τ := by
    rcases List.eq_nil_or_concat τ with he | ⟨P, x, he⟩
    · exact False.elim (hne he)
    · simp only [List.concat_eq_append] at he
      rw [he, ← List.append_assoc] at heq
      have hx : x = l := by simpa using (List.append_inj' heq rfl).2
      rw [he, hx]
      simp
  have hli := hτ.subset hlτ
  simp only [interval, List.mem_range'_1] at hli
  have hul : u ≤ l := hli.1
  have hlv : l ≤ v := by omega
  refine ⟨hul, hlv, supported_suffix n l (outerLow u) (innerLow u l)
    (outerHigh n v) (innerHigh l v) β τ (lower_split u l hu hul)
    (upper_split n l v hlv hv) (outer_inner_disjoint n u l v hu hul hlv hv) hβ ?_ ht⟩
  rw [interval_split u l v hul hlv] at hτ
  exact hτ.trans ((List.Perm.refl _).append (List.reverse_perm _))

theorem mem_folded_interval (u l v : ℕ) (τ : List ℕ) :
    (l, τ) ∈ foldedTerms (interval u v) ↔
      u ≤ l ∧ l ≤ v ∧ ∃ P ∈ shuffles (innerLow u l) (innerHigh l v), τ = P ++ [l] := by
  constructor
  · intro ht
    obtain ⟨A, V, hc, P, hP, rfl⟩ := (mem_foldedTerms _ _ _).mp ht
    obtain ⟨hul, hlv, he⟩ := interval_cut_unique u v (A, l, V) hc
    have hA := (Prod.mk.inj he).1
    have hV := (Prod.mk.inj (Prod.mk.inj he).2).2
    change A = innerLow u l at hA
    change V = (innerHigh l v).reverse at hV
    subst A V
    exact ⟨hul, hlv, P, by simpa using hP, rfl⟩
  · rintro ⟨hul, hlv, P, hP, rfl⟩
    exact (mem_foldedTerms _ _ _).mpr ⟨_, _, interval_cut u l v hul hlv,
      P, by simpa using hP, rfl⟩

theorem suffixTerms_interval_perm (n u v : ℕ) (hu : 2 ≤ u) (huv : u ≤ v)
    (hv : v ≤ n - 2) (β : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v)) :
    (suffixTerms n β (interval u v)).Perm
      ((foldedTerms (interval u v)).map fun t => (t.1, β ++ t.2)) := by
  have hinj : Function.Injective (fun t : ℕ × List ℕ => (t.1, β ++ t.2)) := by
    intro a b he
    change (a.1, β ++ a.2) = (b.1, β ++ b.2) at he
    exact Prod.ext (Prod.mk.inj he).1 (List.append_cancel_left (Prod.mk.inj he).2)
  have hnd : (suffixTerms n β (interval u v)).Nodup := (terms_nodup n).filter _
  rw [List.perm_ext_iff_of_nodup hnd
    ((foldedTerms_nodup _ (interval_nodup u v)).map hinj)]
  rintro ⟨l, W⟩
  constructor
  · intro ht
    obtain ⟨τ, hτ, rfl, ht⟩ := (mem_suffixTerms n l β _ W).mp ht
    have hh := supported_interval_suffix n u l v hu huv hv β τ
      (perm_of_mem_shuffles _ _ _ hβ).subset hτ ht
    exact List.mem_map.mpr ⟨(l, τ), (mem_folded_interval u l v τ).mpr hh, rfl⟩
  · intro ht
    obtain ⟨⟨x, τ⟩, hf, he⟩ := List.mem_map.mp ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hp := foldedTerms_perm _ x τ hf
    obtain ⟨hul, hlv, P, hP, rfl⟩ := (mem_folded_interval u x v τ).mp hf
    apply (mem_suffixTerms n x β _ _).mpr
    refine ⟨P ++ [x], hp, rfl, ?_⟩
    apply (mem_terms_iff n x _).mpr
    refine ⟨(mem_hardLabels_iff n x).mpr ⟨by omega, by omega⟩, β ++ P, ?_, ?_⟩
    · rw [lower_split u x hu hul, upper_split n x v hlv hv]
      exact mem_shuffles_of_shuffle (shuffle_append (shuffle_of_mem _ _ _ hβ)
        (shuffle_of_mem _ _ _ hP))
    · simp only [List.append_assoc]

theorem supported_interval_prefix (n u l v : ℕ) (hu : 2 ≤ u) (huv : u ≤ v)
    (hv : v ≤ n - 2) (β τ : List ℕ) (hβ : β ⊆ outerLow u ++ outerHigh n v)
    (hτ : τ.Perm (interval u v)) (ht : (l, β ++ τ) ∈ terms n) :
    β ∈ shuffles (outerLow u) (outerHigh n v) := by
  obtain ⟨hul, hlv, P, hP, rfl⟩ :=
    supported_interval_suffix n u l v hu huv hv β τ hβ hτ ht
  obtain ⟨_, σ, hσ, heq⟩ := (mem_terms_iff n l _).mp ht
  have hpref : β ++ P = σ := List.append_cancel_right
    (by simpa only [List.append_assoc] using heq)
  rw [← hpref, lower_split u l hu hul, upper_split n l v hlv hv] at hσ
  exact prefix_shuffle (outerLow u) (innerLow u l) (outerHigh n v) (innerHigh l v)
    β P hσ (outer_inner_disjoint n u l v hu hul hlv hv) hβ
    (perm_of_mem_shuffles _ _ _ hP).subset

section Rows
variable {K : Type*} [Field K] [CharZero K]
open DiskPeriodBG FoldedRowCoefficient136

omit [Field K] [CharZero K] in
theorem q_eq_sp (n l : ℕ) (hl : l ≤ n - 2) (hn : 4 ≤ n)
    (s : ℕ → ℕ → K) : q n s l = sp s (n - 1) l := by
  simp only [q, sp, ite_eq_right (show ¬ n - 1 ≤ l by omega)]

theorem interval_rowPhase (n u l v : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (hul : u ≤ l) (hlv : l ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (β P : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (hP : P ∈ shuffles (innerLow u l) (innerHigh l v)) :
    E n s l (β ++ P ++ [l]) = rowPhase s (n - 1) (intervalL n u v s β)
      (innerLow u l) l (innerHigh l v).reverse P := by
  rw [interval_phase_111 n u l v hn hn4 hu hul hlv hv s β P hβ hP]
  unfold rowPhase ActualBGFolded126.prefixQ
  rw [q_eq_sp n l (by omega) hn4 s]
  congr 4
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simp only [innerLow, List.mem_range'_1] at hi
  exact q_eq_sp n i (by omega) hn4 s

theorem rowTerm_interval (n u v : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (hv : v ≤ n - 2) (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (c : List ℕ × ℕ × List ℕ) (hc : c ∈ cuts1 (interval u v))
    (P : List ℕ) (hP : P ∈ shuffles c.1 c.2.2.reverse) :
    rowTerm n s B β (c.2.1, β ++ (P ++ [c.2.1])) =
      (-1 : K) ^ (n - 2 - v) * (-1 : K) ^ c.2.2.length *
      ((-sp s (n - 1) c.2.1 * (rowPhase s (n - 1) (intervalL n u v s β)
        c.1 c.2.1 c.2.2 P)^2 / 2 - (sp s (n - 1) c.2.1)^3 / 6) *
          (numer s (P ++ [c.2.1, n - 1]) B).1 +
        sp s (n - 1) c.2.1 * (numer s (P ++ [c.2.1, n - 1]) B).2 / 6) := by
  obtain ⟨hul, hlv, he⟩ := interval_cut_unique u v c hc
  have hA : c.1 = innerLow u c.2.1 := congrArg Prod.fst he
  have hV : c.2.2 = (innerHigh c.2.1 v).reverse := congrArg (fun t => t.2.2) he
  have hphase := interval_rowPhase n u c.2.1 v hn hn4 hu hul hlv hv s β P hβ
    (by simpa only [hA, hV, List.reverse_reverse] using hP)
  have hphase' : E n s c.2.1 (β ++ P ++ [c.2.1]) =
      rowPhase s (n - 1) (intervalL n u v s β) c.1 c.2.1 c.2.2 P := by
    simpa only [hA, hV] using hphase
  have hlen : c.2.2.length = v - c.2.1 := by
    rw [hV]
    simp only [innerHigh, List.length_reverse, List.length_range']
  have heta : (eta n c.2.1 : K) =
      (-1 : K) ^ (n - 2 - v) * (-1 : K) ^ c.2.2.length := by
    rw [eta_interval_factor n c.2.1 v
      ((mem_hardLabels_iff n c.2.1).mpr ⟨by omega, by omega⟩) hlv hv, hlen]
    push_cast
    rfl
  unfold rowTerm
  simp only [List.drop_left]
  rw [← List.append_assoc β P [c.2.1], hphase', heta, q_eq_sp n c.2.1 (by omega) hn4 s]
  simp only [List.append_assoc, List.singleton_append]

theorem cutRow_eq_cubicRow (n u v : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v)) :
    cutRow n s B β (interval u v) = (-1 : K) ^ (n - 2 - v) *
      cubicRow s (n - 1) B (interval u v) (intervalL n u v s β) := by
  rw [cutRow_eq_suffixTerms n s B β _ (interval_nodup u v)]
  rw [((suffixTerms_interval_perm n u v hu huv hv β hβ).map (rowTerm n s B β)).sum_eq]
  unfold foldedTerms cubicRow
  simp only [List.map_map, Function.comp_def]
  rw [List.map_flatMap]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  rw [← mul_assoc, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro P hP
  exact rowTerm_interval n u v hn hn4 hu hv s B β hβ c hc P hP

/-- The actual canonical cut row vanishes on the folded Ward domain. The
support, phase and external sign are derived from the literal row. -/
theorem cutRow_interval_zero (n u v : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (hB : B.Perm (interval u v ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B) (hroot : sA s B = 0) :
    cutRow n s B β (interval u v) = 0 := by
  rw [cutRow_eq_cubicRow n u v hn hn4 hu huv hv s B β hβ]
  rw [cubicRow_zero s (n - 1) B (interval u v) (intervalL n u v s β)
    (interval_nodup u v) (by simp only [interval, List.mem_range'_1]; omega)
    hB hproper hroot, mul_zero]

theorem cutRow_zero_of_outer_nonsupport (n u v : ℕ) (hu : 2 ≤ u) (huv : u ≤ v)
    (hv : v ≤ n - 2) (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ⊆ outerLow u ++ outerHigh n v)
    (hnot : β ∉ shuffles (outerLow u) (outerHigh n v)) :
    cutRow n s B β (interval u v) = 0 := by
  have he : suffixTerms n β (interval u v) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨l, W⟩ ht
    obtain ⟨τ, hτ, rfl, ht⟩ := (mem_suffixTerms n l β _ W).mp ht
    exact hnot (supported_interval_prefix n u l v hu huv hv β τ hβ hτ ht)
  rw [cutRow_eq_suffixTerms n s B β _ (interval_nodup u v), he]
  simp

/-- All exterior orderings are covered: unsupported ones vanish by the
literal canonical enumeration, and supported ones use the actual BG Ward row. -/
theorem cutRow_interval_zero_all_exterior (n u v : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ n - 2)
    (s : ℕ → ℕ → K) (B β : List ℕ)
    (hβ : β ⊆ outerLow u ++ outerHigh n v)
    (hB : B.Perm (interval u v ++ [n - 1]))
    (hproper : DiskAmputatedSine085.ProperRegular s B) (hroot : sA s B = 0) :
    cutRow n s B β (interval u v) = 0 := by
  by_cases hb : β ∈ shuffles (outerLow u) (outerHigh n v)
  · exact cutRow_interval_zero n u v hn hn4 hu huv hv s B β hb hB hproper hroot
  · exact cutRow_zero_of_outer_nonsupport n u v hu huv hv s B β hβ hb

end Rows
end YMEYM.CanonicalFoldedRow139
