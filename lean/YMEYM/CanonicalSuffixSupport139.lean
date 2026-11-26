import YMEYM.CanonicalRowSupport132
import YMEYM.ShuffleBridge126
import YMEYM.CayleyRowIdentity
import YMEYM.DiskOrdinaryAllN

set_option autoImplicit false
namespace YMEYM.CanonicalSuffixSupport139
open DiskKernelRows BraidedShuffleCoefficient102 ActualBGFolded126 CayleyRowIdentity

theorem listShuffle_filter {α : Type*} (p : α → Bool)
    {U V P : List α} (h : IsListShuffle U V P) :
    IsListShuffle (U.filter p) (V.filter p) (P.filter p) := by
  induction h with
  | nil => exact IsListShuffle.nil
  | takeLeft x h ih =>
      by_cases hx : p x = true
      · simpa [hx] using IsListShuffle.takeLeft x ih
      · simpa [hx] using ih
  | takeRight x h ih =>
      by_cases hx : p x = true
      · simpa [hx] using IsListShuffle.takeRight x ih
      · simpa [hx] using ih

theorem mem_shuffles_filter {α : Type*} (p : α → Bool)
    {U V P : List α} (h : P ∈ shuffles U V) :
    P.filter p ∈ shuffles (U.filter p) (V.filter p) :=
  (listShuffle_iff_mem _ _ _).mp
    (listShuffle_filter p ((listShuffle_iff_mem _ _ _).mpr h))

theorem listShuffle_split {α : Type*} (β P : List α) {U V : List α}
    (h : IsListShuffle U V (β ++ P)) :
    ∃ U₀ U₁ V₀ V₁, U = U₀ ++ U₁ ∧ V = V₀ ++ V₁ ∧
      IsListShuffle U₀ V₀ β ∧ IsListShuffle U₁ V₁ P := by
  induction β generalizing U V with
  | nil => exact ⟨[], U, [], V, rfl, rfl, IsListShuffle.nil, h⟩
  | cons x β ih =>
      cases h with
      | takeLeft _ h =>
          obtain ⟨U₀, U₁, V₀, V₁, rfl, rfl, hβ, hP⟩ := ih h
          exact ⟨x :: U₀, U₁, V₀, V₁, rfl, rfl, IsListShuffle.takeLeft x hβ, hP⟩
      | takeRight _ h =>
          obtain ⟨U₀, U₁, V₀, V₁, rfl, rfl, hβ, hP⟩ := ih h
          exact ⟨U₀, U₁, x :: V₀, V₁, rfl, rfl, IsListShuffle.takeRight x hβ, hP⟩

theorem range_suffix (a m : ℕ) (U V : List ℕ) (h : List.range' a m = U ++ V) :
    V = List.range' (a + U.length) (m - U.length) := by
  have hh := congrArg (List.drop U.length) h
  simpa [List.drop_range'] using hh.symm

theorem reverse_range_suffix (a m : ℕ) (U V : List ℕ)
    (h : (List.range' a m).reverse = U ++ V) :
    V = (List.range' a V.length).reverse := by
  have hlen := congrArg List.length h
  simp only [List.length_reverse, List.length_range', List.length_append] at hlen
  have hrev := congrArg List.reverse h
  simp only [List.reverse_reverse, List.reverse_append] at hrev
  have hv := congrArg (List.take V.length) hrev
  have hle : V.length ≤ m := by omega
  rw [List.take_range'_of_length_ge hle] at hv
  have ht : (V.reverse ++ U.reverse).take V.length = V.reverse := by
    simpa only [List.length_reverse] using
      (List.take_append_length (l₁ := V.reverse) (l₂ := U.reverse))
  rw [ht] at hv
  simpa using (congrArg List.reverse hv).symm

theorem interval_cut_word (u l v : ℕ) (hul : u ≤ l) (hlv : l ≤ v) :
    List.range' u (l - u) ++ l :: List.range' (l + 1) (v - l) =
      List.range' u (v + 1 - u) := by
  apply (mem_cuts1 (t := (List.range' u (l - u), l, List.range' (l + 1) (v - l)))).mp
  rw [cuts1_range']
  apply List.mem_map.mpr
  refine ⟨l, ?_, ?_⟩
  · rw [List.mem_range'_1]
    constructor <;> omega
  · simp only [Prod.mk.injEq, true_and]
    congr 1
    omega

/-- Removing an exterior prefix from the actual shuffle generator preserves
the interior shuffle, with its inherited order. -/
theorem suffix_shuffle {α : Type*} [DecidableEq α]
    (A₀ A₁ B₀ B₁ β P : List α)
    (h : β ++ P ∈ shuffles (A₀ ++ A₁) (B₀ ++ B₁))
    (hdis : ∀ x ∈ A₀ ++ B₀, x ∉ A₁ ++ B₁)
    (hβ : β ⊆ A₀ ++ B₀) (hP : P ⊆ A₁ ++ B₁) :
    P ∈ shuffles A₁ B₁ := by
  let p : α → Bool := fun x => decide (x ∈ A₁ ++ B₁)
  have hout (L : List α) (hL : L ⊆ A₀ ++ B₀) : L.filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simpa [p] using hdis x (hL hx)
  have hin (L : List α) (hL : L ⊆ A₁ ++ B₁) : L.filter p = L := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa [p] using hL hx
  have hf := mem_shuffles_filter p h
  simpa only [List.filter_append, hout β hβ,
    hout A₀ (List.subset_append_left _ _), hout B₀ (List.subset_append_right _ _),
    hin A₁ (List.subset_append_left _ _), hin B₁ (List.subset_append_right _ _),
    hin P hP, List.nil_append] using hf

theorem prefix_shuffle {α : Type*} [DecidableEq α]
    (A₀ A₁ B₀ B₁ β P : List α)
    (h : β ++ P ∈ shuffles (A₀ ++ A₁) (B₀ ++ B₁))
    (hdis : ∀ x ∈ A₀ ++ B₀, x ∉ A₁ ++ B₁)
    (hβ : β ⊆ A₀ ++ B₀) (hP : P ⊆ A₁ ++ B₁) :
    β ∈ shuffles A₀ B₀ := by
  let p : α → Bool := fun x => decide (x ∈ A₀ ++ B₀)
  have hout (L : List α) (hL : L ⊆ A₀ ++ B₀) : L.filter p = L := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa [p] using hL hx
  have hin (L : List α) (hL : L ⊆ A₁ ++ B₁) : L.filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have hn : x ∉ A₀ ++ B₀ := fun ho => hdis x ho (hL hx)
    simpa [p] using hn
  have hf := mem_shuffles_filter p h
  simpa only [List.filter_append, hout β hβ,
    hout A₀ (List.subset_append_left _ _), hout B₀ (List.subset_append_right _ _),
    hin A₁ (List.subset_append_left _ _), hin B₁ (List.subset_append_right _ _),
    hin P hP, List.append_nil] using hf

/-- The converse support decomposition, stated for explicit prefix/interior
chain splits. Its assumptions only describe finite words and disjoint labels. -/
theorem supported_suffix (n l : ℕ) (A₀ A₁ B₀ B₁ β τ : List ℕ)
    (hlo : lowerBlock l = A₀ ++ A₁) (hup : upperBlock n l = B₀ ++ B₁)
    (hdis : ∀ x ∈ A₀ ++ B₀, x ∉ A₁ ++ B₁)
    (hβ : β ⊆ A₀ ++ B₀) (hτ : τ.Perm (A₁ ++ [l] ++ B₁))
    (hsupport : (l, β ++ τ) ∈ terms n) :
    ∃ P ∈ shuffles A₁ B₁, τ = P ++ [l] := by
  obtain ⟨_, σ, hσ, heq⟩ :=
    (CanonicalRowSupport132.mem_terms_iff n l (β ++ τ)).mp hsupport
  rcases List.eq_nil_or_concat τ with rfl | ⟨P, x, rfl⟩
  · have hlen := hτ.length_eq
    simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
    omega
  · simp only [List.concat_eq_append] at *
    rw [← List.append_assoc] at heq
    obtain ⟨hpre, hlast⟩ := List.append_inj' heq rfl
    have hx : x = l := by simpa using hlast
    subst x
    have hmid : (A₁ ++ [l] ++ B₁).Perm ((A₁ ++ B₁) ++ [l]) := by
      simpa only [List.append_assoc] using
        List.Perm.append_left A₁ (List.perm_append_comm (l₁ := [l]) (l₂ := B₁))
    have hp : P.Perm (A₁ ++ B₁) :=
      (List.perm_append_right_iff [l]).mp (hτ.trans hmid)
    rw [← hpre, hlo, hup] at hσ
    exact ⟨P, suffix_shuffle A₀ A₁ B₀ B₁ β P hσ hdis hβ hp.subset, rfl⟩

/-- Every nonempty suffix of a literal canonical support word is a permutation
of a contiguous hard-label interval containing the final pivot. -/
theorem supported_suffix_interval (n l : ℕ) (β τ : List ℕ) (hne : τ ≠ [])
    (ht : (l, β ++ τ) ∈ terms n) :
    ∃ u v, 2 ≤ u ∧ u ≤ l ∧ l ≤ v ∧ v ≤ n - 2 ∧
      τ.Perm (List.range' u (v + 1 - u)) := by
  obtain ⟨hl, σ, hσ, heq⟩ :=
    (CanonicalRowSupport132.mem_terms_iff n l (β ++ τ)).mp ht
  have hlb := (CanonicalRowSupport132.mem_hardLabels_iff n l).mp hl
  rcases List.eq_nil_or_concat τ with rfl | ⟨P, x, rfl⟩
  · exact False.elim (hne rfl)
  · simp only [List.concat_eq_append] at *
    rw [← List.append_assoc] at heq
    obtain ⟨hpre, hlast⟩ := List.append_inj' heq rfl
    have hx : x = l := by simpa using hlast
    subst x
    rw [← hpre] at hσ
    obtain ⟨U₀, U₁, V₀, V₁, hU, hV, _, hP⟩ :=
      listShuffle_split β P ((listShuffle_iff_mem _ _ _).mpr hσ)
    have hUl := congrArg List.length hU
    have hVl := congrArg List.length hV
    simp only [lowerBlock, upperBlock, List.length_reverse, List.length_range',
      List.length_append] at hUl hVl
    have hu : 2 + U₀.length ≤ l := by omega
    have hv : l + V₁.length ≤ n - 2 := by omega
    refine ⟨2 + U₀.length, l + V₁.length, by omega, hu, by omega, hv, ?_⟩
    have hUr := range_suffix 2 (l - 2) U₀ U₁ hU
    have hVr := reverse_range_suffix (l + 1) (n - 2 - l) V₀ V₁ hV
    have hVr' : V₁.reverse = List.range' (l + 1) V₁.length := by
      simpa using congrArg List.reverse hVr
    have hw : U₁ ++ l :: V₁.reverse =
        List.range' (2 + U₀.length) (l + V₁.length + 1 - (2 + U₀.length)) := by
      rw [hUr, hVr', show l - 2 - U₀.length = l - (2 + U₀.length) by omega]
      simpa using interval_cut_word (2 + U₀.length) l (l + V₁.length) hu (by omega)
    have hp := (perm_of_mem_shuffles U₁ V₁ P ((listShuffle_iff_mem _ _ _).mp hP)).append_right [l]
    have hr : (U₁ ++ V₁ ++ [l]).Perm (U₁ ++ l :: V₁.reverse) := by
      simpa only [List.append_assoc, List.singleton_append] using
        List.Perm.append_left U₁
          ((List.perm_append_comm (l₁ := V₁) (l₂ := [l])).trans
            (List.Perm.cons l (List.reverse_perm V₁).symm))
    rw [hw] at hr
    exact hp.trans hr

theorem cut_middle_mem {α : Type*} {I : List α} {c : List α × α × List α}
    (hc : c ∈ cuts1 I) : c.2.1 ∈ I := by
  rw [← mem_cuts1.mp hc]
  simp

theorem cuts1_middle_inj {α : Type*} (I : List α) (hI : I.Nodup) :
    ∀ c ∈ cuts1 I, ∀ d ∈ cuts1 I, c.2.1 = d.2.1 → c = d := by
  induction I with
  | nil => simp [cuts1_nil]
  | cons x I ih =>
      obtain ⟨hx, hI⟩ := List.nodup_cons.mp hI
      intro c hc d hd heq
      rw [cuts1_cons, List.mem_cons] at hc hd
      rcases hc with rfl | hc
      · rcases hd with rfl | hd
        · rfl
        · obtain ⟨d, hd0, rfl⟩ := List.mem_map.mp hd
          have he : x = d.2.1 := heq
          exact False.elim (hx (he.symm ▸ cut_middle_mem hd0))
      · obtain ⟨c, hc0, rfl⟩ := List.mem_map.mp hc
        rcases hd with rfl | hd
        · have he : c.2.1 = x := heq
          exact False.elim (hx (he ▸ cut_middle_mem hc0))
        · obtain ⟨d, hd0, rfl⟩ := List.mem_map.mp hd
          have hcd := ih hI c hc0 d hd0 heq
          subst d
          rfl

def foldedTerms (I : List ℕ) : List (ℕ × List ℕ) :=
  (cuts1 I).flatMap fun c =>
    (shuffles c.1 c.2.2.reverse).map fun P => (c.2.1, P ++ [c.2.1])

theorem mem_foldedTerms (I : List ℕ) (x : ℕ) (τ : List ℕ) :
    (x, τ) ∈ foldedTerms I ↔
      ∃ A V, (A, x, V) ∈ cuts1 I ∧
        ∃ P ∈ shuffles A V.reverse, τ = P ++ [x] := by
  unfold foldedTerms
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨A, y, V⟩, hc, P, hP, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨A, V, hc, P, hP, rfl⟩
  · rintro ⟨A, V, hc, P, hP, rfl⟩
    exact ⟨(A, x, V), hc, P, hP, rfl⟩

theorem foldedTerms_nodup (I : List ℕ) (hI : I.Nodup) :
    (foldedTerms I).Nodup := by
  unfold foldedTerms
  rw [List.nodup_flatMap]
  constructor
  · intro c hc
    have hnd : (c.1 ++ c.2.1 :: c.2.2).Nodup := by rw [mem_cuts1.mp hc]; exact hI
    have hdis : ∀ x ∈ c.1, x ∉ c.2.2.reverse := by
      intro x hx hxV
      exact (List.nodup_append.mp hnd).2.2 x hx x
        (List.mem_cons_of_mem _ (List.mem_reverse.mp hxV)) rfl
    apply (CanonicalRowSupport132.shuffles_nodup_of_disjoint _ _ hdis).map
    intro P Q hpq
    exact List.append_cancel_right (Prod.mk.inj hpq).2
  · apply List.Pairwise.imp_of_mem _ (nodup_cuts1 I)
    intro c d hc hd hne τ hτc hτd
    obtain ⟨P, _, hp⟩ := List.mem_map.mp hτc
    obtain ⟨Q, _, hq⟩ := List.mem_map.mp hτd
    have heq := (Prod.mk.inj (hp.trans hq.symm)).1
    exact hne (cuts1_middle_inj I hI c hc d hd heq)

theorem foldedTerms_perm (I : List ℕ) (x : ℕ) (τ : List ℕ)
    (h : (x, τ) ∈ foldedTerms I) : τ.Perm I := by
  obtain ⟨A, V, hc, P, hP, rfl⟩ := (mem_foldedTerms I x τ).mp h
  have hp := (perm_of_mem_shuffles A V.reverse P hP).append_right [x]
  have hr : (A ++ V.reverse ++ [x]).Perm (A ++ x :: V) := by
    have hs := List.Perm.append_left A
      ((List.perm_append_comm (l₁ := V.reverse) (l₂ := [x])).trans
        (List.Perm.cons x (List.reverse_perm V)))
    simpa only [List.append_assoc, List.singleton_append] using hs
  rw [mem_cuts1.mp hc] at hr
  exact hp.trans hr

theorem foldedTerms_snd_inj (I : List ℕ) :
    ∀ c ∈ foldedTerms I, ∀ d ∈ foldedTerms I, c.2 = d.2 → c = d := by
  rintro ⟨x, τ⟩ hc ⟨y, υ⟩ hd heq
  obtain ⟨A, V, _, P, _, hP⟩ := (mem_foldedTerms I x τ).mp hc
  obtain ⟨A', V', _, Q, _, hQ⟩ := (mem_foldedTerms I y υ).mp hd
  have hxy : x = y := by
    rw [hP, hQ] at heq
    simpa using (List.append_inj' heq rfl).2
  exact Prod.ext hxy heq

def suffixTerms (n : ℕ) (β I : List ℕ) : List (ℕ × List ℕ) :=
  (terms n).filter fun t =>
    t.2.take β.length = β ∧ (t.2.drop β.length).Perm I

theorem mem_suffixTerms (n x : ℕ) (β I W : List ℕ) :
    (x, W) ∈ suffixTerms n β I ↔
      ∃ τ, τ.Perm I ∧ W = β ++ τ ∧ (x, W) ∈ terms n := by
  simp only [suffixTerms, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨ht, hpref, hperm⟩
    refine ⟨W.drop β.length, hperm, ?_, ht⟩
    calc
      W = W.take β.length ++ W.drop β.length := (List.take_append_drop ..).symm
      _ = β ++ W.drop β.length := by rw [hpref]
  · rintro ⟨τ, hp, rfl, ht⟩
    exact ⟨ht, by simp, by simpa using hp⟩

/-- Exact regrouping of the literal 029 row terms over all legal suffix
permutations. No canonical phase or amplitude identity is assumed. -/
theorem sum_suffix_terms {K : Type*} [AddCommMonoid K]
    (n : ℕ) (β I : List ℕ) (hI : I.Nodup) (f : ℕ × List ℕ → K) :
    ((I.permutations').map fun τ => ((termsOf n (β ++ τ)).map f).sum).sum =
      ((suffixTerms n β I).map f).sum := by
  have hnd : (I.permutations').Nodup :=
    (List.permutations_perm_permutations' I).nodup_iff.mp (List.nodup_permutations I hI)
  have hkey : ∀ t ∈ suffixTerms n β I, t.2.drop β.length ∈ I.permutations' := by
    intro t ht
    have h := (List.mem_filter.mp ht).2
    simp only [decide_eq_true_eq] at h
    exact List.mem_permutations'.mpr h.2
  have hfilter (τ : List ℕ) (hτ : τ ∈ I.permutations') :
      ((suffixTerms n β I).filter fun t => decide (t.2.drop β.length = τ)) =
        termsOf n (β ++ τ) := by
    have hperm := List.mem_permutations'.mp hτ
    rw [suffixTerms, List.filter_filter, termsOf]
    apply List.filter_congr
    intro t ht
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hdrop, hpref, _⟩
      calc
        t.2 = t.2.take β.length ++ t.2.drop β.length := (List.take_append_drop ..).symm
        _ = β ++ τ := by rw [hpref, hdrop]
    · intro heq
      rw [heq]
      simp [hperm]
  calc
    _ = ((I.permutations').map fun τ =>
        (((suffixTerms n β I).filter fun t => decide (t.2.drop β.length = τ)).map f).sum).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro τ hτ
      rw [hfilter τ hτ]
    _ = _ := DiskOrdinaryAllN.sum_map_filter_key (fun t => t.2.drop β.length)
      f I.permutations' hnd (suffixTerms n β I) hkey

section ActualRows
variable {K : Type*} [Field K] [CharZero K]
open DiskPeriodBG

def cutRow (n : ℕ) (s : ℕ → ℕ → K) (B β I : List ℕ) : K :=
  (I.permutations'.map fun τ =>
    K3row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).1 +
      K1row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).2 / 6).sum

def rowTerm (n : ℕ) (s : ℕ → ℕ → K) (B β : List ℕ)
    (t : ℕ × List ℕ) : K :=
  (eta n t.1 : K) *
    ((-q n s t.1 * (E n s t.1 t.2)^2 / 2 - (q n s t.1)^3 / 6) *
        (numer s (t.2.drop β.length ++ [n - 1]) B).1 +
      q n s t.1 * (numer s (t.2.drop β.length ++ [n - 1]) B).2 / 6)

theorem row_at_suffix (n : ℕ) (s : ℕ → ℕ → K) (B β τ : List ℕ) :
    K3row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).1 +
      K1row n s (β ++ τ) * (numer s (τ ++ [n - 1]) B).2 / 6 =
        ((termsOf n (β ++ τ)).map (rowTerm n s B β)).sum := by
  unfold K3row K1row
  simp only [div_eq_mul_inv, ← List.sum_map_mul_right, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hw := (CanonicalRowSupport132.mem_termsOf_iff n (β ++ τ) t).mp ht
  unfold rowTerm
  rw [hw.2]
  simp only [List.drop_left]
  ring

theorem cutRow_eq_suffixTerms (n : ℕ) (s : ℕ → ℕ → K) (B β I : List ℕ)
    (hI : I.Nodup) :
    cutRow n s B β I = ((suffixTerms n β I).map (rowTerm n s B β)).sum := by
  unfold cutRow
  simp only [row_at_suffix]
  exact sum_suffix_terms n β I hI (rowTerm n s B β)

theorem cutRow_zero_of_noninterval (n : ℕ) (s : ℕ → ℕ → K) (B β I : List ℕ)
    (hI : I.Nodup) (hne : I ≠ [])
    (hgap : ∀ u v, 2 ≤ u → u ≤ v → v ≤ n - 2 →
      ¬ I.Perm (List.range' u (v + 1 - u))) :
    cutRow n s B β I = 0 := by
  have hempty : suffixTerms n β I = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨l, W⟩ ht
    obtain ⟨τ, hτ, rfl, ht⟩ := (mem_suffixTerms n l β I W).mp ht
    have hτne : τ ≠ [] := by
      intro he
      subst τ
      exact hne (List.Perm.nil_eq hτ).symm
    obtain ⟨u, v, hu, hul, hlv, hv, hperm⟩ := supported_suffix_interval n l β τ hτne ht
    exact hgap u v hu (by omega) hv (hτ.symm.trans hperm)
  rw [cutRow_eq_suffixTerms n s B β I hI, hempty]
  simp

end ActualRows
end YMEYM.CanonicalSuffixSupport139
