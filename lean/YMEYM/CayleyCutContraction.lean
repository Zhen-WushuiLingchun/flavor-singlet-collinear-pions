import YMEYM.CayleyMarkedCut

/-!
# The prefix-channel contraction of the actual Cayley recursion (generic form)

Fix a subring `Rg` of the coefficient field (the "regular" elements: in the application, the
power series inside the Laurent series). For a word `I ++ R` with `|I|` odd, assume

* every Cayley vertex of a partition of a prefix `I ++ T` or of its contraction lies in `Rg`
  (`hvert`);
* the current of every block that does not contain the prefix channel — an interval of `I ++ R`
  at a positive position, or a prefix shorter than `I` — lies in `Rg` (`hcurr`);
* the inverse propagator of every proper prefix `I ++ T` strictly longer than `I` (`T` a proper
  nonempty even prefix of `R`) lies in `Rg` (`hprop`).

Then (`numer_contract`, `curr_contract`), for the contracted word `x :: T`, `x = I.sum`,

  `numer (I ++ T) − curr I · numer (x :: T) ∈ Rg`,  `curr (I ++ T) − curr I · curr (x :: T) ∈ Rg`,

i.e. the whole dependence of the actual numerator on the prefix channel is the single factor
`curr I = −numer I / s_I` multiplying the actual numerator of the contracted word. This is proved by
strong induction on `|T|` from `CayleyMarkedCut.numer_split` and the actual recursion `curr_eq`;
nothing about factorisation is assumed.
-/

set_option autoImplicit false

namespace YMEYM.CayleyCutContraction

open CayleyTrees CayleyMarkedCut

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (Rg : Subring K)

section Positions

variable {α : Type*}

theorem occurs_cons_of_pos {x : α} {T b : List α} {j : ℕ} (h : occurs (x :: T) j b) (hj : 1 ≤ j) :
    occurs T (j - 1) b := by
  rw [occurs] at h ⊢
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simpa [List.drop_succ_cons] using h

theorem occurs_append_right {I T b : List α} {j : ℕ} (h : occurs T j b) :
    occurs (I ++ T) (I.length + j) b := by
  rw [occurs] at h ⊢
  rw [← List.drop_drop, List.drop_left]
  exact h

theorem hd_ne_nil {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w) : hd p ≠ [] := by
  have hne := (mem_oddSplits_iff.mp hp).2.1
  cases p with
  | nil => exact absurd rfl (ne_nil_of_mem_oddSplits hp)
  | cons b q => exact hne b (List.mem_cons_self ..)

theorem hd_length_pos {w : List α} {p : List (List α)} (hp : p ∈ oddSplits w) : 0 < (hd p).length :=
  List.length_pos_of_ne_nil (hd_ne_nil hp)

theorem tail_hd_prefix {x : α} {T : List α} {p : List (List α)} (hp : p ∈ oddSplits (x :: T)) :
    (hd p).tail <+: T := by
  obtain ⟨d, q, rfl⟩ := oddSplits_cons_shape hp
  have h := hd_prefix hp
  simp only [hd, List.headD_cons] at h ⊢
  simpa using h

theorem tail_hd_length_lt {x : α} {T : List α} {p : List (List α)} (hp : p ∈ oddSplits (x :: T)) :
    (hd p).tail.length + 2 ≤ T.length := by
  have hmem : hd p ∈ p := by
    cases p with
    | nil => exact absurd rfl (ne_nil_of_mem_oddSplits hp)
    | cons b q => exact List.mem_cons_self ..
  have := length_add_two_le_of_mem_oddSplits hp hmem
  have hpos := hd_length_pos hp
  simp only [List.length_cons] at this
  simp only [List.length_tail]
  omega

end Positions

/-! ### The generic contraction -/

section Generic

variable (I R : List V) (hI : I.length % 2 = 1)
  (hvert : ∀ T : List V, T <+: R → ∀ p : List (List V),
    p ∈ oddSplits (I ++ T) ∨ p ∈ oddSplits (I.sum :: T) → vertex B p ∈ Rg)
  (hcurr : ∀ (j : ℕ) (b : List V), occurs (I ++ R) j b → (0 < j ∨ b.length < I.length) →
    curr B b ∈ Rg)
  (hprop : ∀ T : List V, T <+: R → T ≠ [] → T ≠ R → T.length % 2 = 0 → (prop B (I ++ T))⁻¹ ∈ Rg)

include hcurr in
/-- Blocks after the first one of a partition of `I ++ T` have regular currents. -/
theorem tail_blocks_mem {T : List V} (hT : T <+: R) {p : List (List V)} (hp : p ∈ oddSplits (I ++ T)) :
    (p.tail.map (curr B)).prod ∈ Rg := by
  apply Rg.list_prod_mem
  intro y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨j, hj, hocc⟩ := occurs_of_mem_tail hp hb
  obtain ⟨T', rfl⟩ := hT
  rw [← List.append_assoc] at hcurr
  exact hcurr j b (occurs_append_left T' hocc) (Or.inl (lt_of_lt_of_le (hd_length_pos hp) hj))

include hcurr in
/-- Blocks after the first one of a partition of the contracted word have regular currents. -/
theorem tail_blocks_mem_contracted (hI : I.length % 2 = 1) {T : List V} (hT : T <+: R)
    {p : List (List V)} (hp : p ∈ oddSplits (I.sum :: T)) : (p.tail.map (curr B)).prod ∈ Rg := by
  apply Rg.list_prod_mem
  intro y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨j, hj, hocc⟩ := occurs_of_mem_tail hp hb
  have hj1 : 1 ≤ j := le_trans (hd_length_pos hp) hj
  have h1 := occurs_append_right (I := I) (occurs_cons_of_pos hocc hj1)
  obtain ⟨T', rfl⟩ := hT
  rw [← List.append_assoc] at hcurr
  refine hcurr _ b (occurs_append_left T' h1) (Or.inl ?_)
  have := hd_length_pos hp
  omega

include hcurr hvert in
/-- The partitions whose first block is shorter than `I` contribute a regular sum. -/
theorem short_first_block_mem {T : List V} (hT : T <+: R) :
    (((oddSplits (I ++ T)).filter fun p => decide ((hd p).length < I.length)).map fun p =>
        vertex B p * (p.map (curr B)).prod).sum ∈ Rg := by
  apply Rg.list_sum_mem
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  simp only [List.mem_filter, decide_eq_true_eq] at hp
  refine Rg.mul_mem (hvert T hT p (Or.inl hp.1)) ?_
  have hp1 := hp.1
  cases p with
  | nil => exact absurd rfl (ne_nil_of_mem_oddSplits hp1)
  | cons b q =>
    simp only [List.map_cons, List.prod_cons]
    refine Rg.mul_mem ?_ (tail_blocks_mem B Rg I R hcurr hT hp1)
    obtain ⟨T', rfl⟩ := hT
    have hocc := occurs_hd hp1
    rw [← List.append_assoc] at hcurr
    exact hcurr 0 b (occurs_append_left T' hocc) (Or.inr (by simpa [hd] using hp.2))

/-- The contraction statements for a prefix `T` of `R`. -/
def Stmt (T : List V) : Prop :=
  (2 ≤ T.length → T.length % 2 = 0 →
    numer B (I ++ T) - curr B I * numer B (I.sum :: T) ∈ Rg) ∧
  (T ≠ R → curr B (I ++ T) - curr B I * curr B (I.sum :: T) ∈ Rg)

include hI hvert hcurr hprop in
theorem stmt_all : ∀ (n : ℕ) (T : List V), T.length = n → T <+: R → Stmt B Rg I R T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hTn hT
    -- the numerator statement
    have hnum : 2 ≤ T.length → T.length % 2 = 0 →
        numer B (I ++ T) - curr B I * numer B (I.sum :: T) ∈ Rg := by
      intro h2 heven
      rw [numer_split B I T hI]
      -- the induced currents of the expanded first blocks
      have hε : ∀ p' ∈ oddSplits (I.sum :: T),
          curr B (I ++ (hd p').tail) - curr B I * curr B (hd p') ∈ Rg := by
        intro p' hp'
        obtain ⟨d, q, rfl⟩ := oddSplits_cons_shape hp'
        have hpre : d <+: T := by simpa [hd] using tail_hd_prefix hp'
        have hlt : d.length + 2 ≤ T.length := by simpa [hd] using tail_hd_length_lt hp'
        have hdR : d ≠ R := by
          intro hdR
          have : T.length ≤ R.length := hT.length_le
          rw [hdR] at hlt
          omega
        have := (ih d.length (by omega) d rfl (hpre.trans hT)).2 hdR
        simpa [hd] using this
      -- split each summand
      have hsum : ((oddSplits (I.sum :: T)).map fun p' =>
          vertex B p' * (curr B (I ++ (hd p').tail) * (p'.tail.map (curr B)).prod)).sum =
          curr B I * numer B (I.sum :: T) +
          ((oddSplits (I.sum :: T)).map fun p' =>
            vertex B p' * ((curr B (I ++ (hd p').tail) - curr B I * curr B (hd p')) *
              (p'.tail.map (curr B)).prod)).sum := by
        rw [numer_eq, ← List.sum_map_mul_left, ← List.sum_map_add]
        congr 1
        refine List.map_congr_left fun p' hp' => ?_
        obtain ⟨d, q, rfl⟩ := oddSplits_cons_shape hp'
        simp only [hd, List.headD_cons, List.tail_cons, List.map_cons, List.prod_cons]
        ring
      rw [hsum]
      have hrest : ((oddSplits (I.sum :: T)).map fun p' =>
          vertex B p' * ((curr B (I ++ (hd p').tail) - curr B I * curr B (hd p')) *
            (p'.tail.map (curr B)).prod)).sum ∈ Rg := by
        apply Rg.list_sum_mem
        intro y hy
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hy
        exact Rg.mul_mem (hvert T hT p' (Or.inr hp')) (Rg.mul_mem (hε p' hp')
          (tail_blocks_mem_contracted B Rg I R hcurr hI hT hp'))
      have hshort := short_first_block_mem B Rg I R hvert hcurr hT
      have := Rg.add_mem hrest hshort
      convert this using 1
      ring
    refine ⟨hnum, fun hTR => ?_⟩
    -- the current statement
    by_cases h0 : T = []
    · subst h0
      simp [curr_singleton]
    by_cases hodd : T.length % 2 = 1
    · have he1 : (I ++ T).length % 2 = 0 := by simp only [List.length_append]; omega
      have he2 : (I.sum :: T).length % 2 = 0 := by simp only [List.length_cons]; omega
      have hn1 : (I ++ T).length ≠ 1 := by simp only [List.length_append]; omega
      have hn2 : (I.sum :: T).length ≠ 1 := by simp only [List.length_cons]; omega
      rw [curr_of_length_ne_one _ hn1, curr_of_length_ne_one _ hn2, numer_of_even _ he1,
        numer_of_even _ he2]
      simp
    have heven : T.length % 2 = 0 := by omega
    have h2 : 2 ≤ T.length := by
      have := List.length_pos_of_ne_nil h0
      omega
    have hN := hnum h2 heven
    have hn1 : (I ++ T).length ≠ 1 := by simp only [List.length_append]; omega
    have hn2 : (I.sum :: T).length ≠ 1 := by simp only [List.length_cons]; omega
    have hpp : prop B (I.sum :: T) = prop B (I ++ T) := by
      simp [prop, total]
    rw [curr_of_length_ne_one _ hn1, curr_of_length_ne_one _ hn2, hpp, div_eq_mul_inv, div_eq_mul_inv]
    have hinv := hprop T hT h0 hTR heven
    have : -numer B (I ++ T) * (prop B (I ++ T))⁻¹ -
        curr B I * (-numer B (I.sum :: T) * (prop B (I ++ T))⁻¹) =
        -((numer B (I ++ T) - curr B I * numer B (I.sum :: T)) * (prop B (I ++ T))⁻¹) := by ring
    rw [this]
    exact Rg.neg_mem (Rg.mul_mem hN hinv)

include hI hvert hcurr hprop in
/-- **Numerator contraction.** -/
theorem numer_contract (T : List V) (hT : T <+: R) (h2 : 2 ≤ T.length) (heven : T.length % 2 = 0) :
    numer B (I ++ T) - curr B I * numer B (I.sum :: T) ∈ Rg :=
  (stmt_all B Rg I R hI hvert hcurr hprop T.length T rfl hT).1 h2 heven

include hI hvert hcurr hprop in
/-- **Current contraction** (proper prefixes). -/
theorem curr_contract (T : List V) (hT : T <+: R) (hTR : T ≠ R) :
    curr B (I ++ T) - curr B I * curr B (I.sum :: T) ∈ Rg :=
  (stmt_all B Rg I R hI hvert hcurr hprop T.length T rfl hT).2 hTR

end Generic

end YMEYM.CayleyCutContraction
