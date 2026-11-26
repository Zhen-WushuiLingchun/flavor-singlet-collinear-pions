import YMEYM.CayleyGramDeformation

/-! On-shell shuffle primitivity of the actual Cayley numerator.

The 040 off-diagonal Gram deformation preserves null letters and makes
every nontrivial channel nonzero. The actual 039 shuffle character is used
there, multiplied by the whole-word mass. Its unique whole-word current
contributes minus twice the actual numerator. All other current blocks
specialize on the physical proper-odd-channel domain. No shuffle, KK, BCJ,
or amplitude-reconstruction relation is assumed at the endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace YMEYM.ActualCayleyKK148
noncomputable section
open CayleyTrees CayleyRowIdentity CayleyShuffleSplits CayleyShuffleCharacter
open CayleyPairingSpecialization CayleySoftRegular

theorem cOS_map {α β : Type*} (f : α → β) (w : List α) :
    cOS (w.map f) = (cOS w).map (List.map (List.map f)) := by
  rw [cOS, cOS, splits_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro bs _
  simp only [Function.comp_def, List.length_map, List.all_map]

theorem cOS_odd_perm {α : Type*} (w : List α) (ho : w.length % 2 = 1) :
    (cOS w).Perm ([w] :: oddSplits w) := by
  apply (List.perm_ext_iff_of_nodup (nodup_cOS w) ?_).mpr
  · intro bs
    constructor
    · intro hb
      have hf := flatten_of_mem_cOS hb
      have hpar := (length_mod_two_of_mem_cOS hb).trans ho
      by_cases h1 : bs.length = 1
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp h1
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hf
        subst b
        exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        apply mem_oddSplits_iff.mpr
        refine ⟨hf, ?_, hpar, by omega, odd_of_mem_cOS hb⟩
        intro b hmem he
        have := odd_of_mem_cOS hb b hmem
        simp [he] at this
    · intro hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact mem_cOS_iff.mpr ⟨by simp, by simpa using ho⟩
      · have h := mem_oddSplits_iff.mp hb
        exact mem_cOS_iff.mpr ⟨h.1, h.2.2.2.2⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_, nodup_oddSplits w⟩
    intro h
    have := three_le_card_of_mem_oddSplits h
    simp at this

section Pairing
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module (LaurentSeries K) W]
variable {α : Type*}
variable (B : V →ₗ[K] V →ₗ[K] K)
variable (D : W →ₗ[LaurentSeries K] W →ₗ[LaurentSeries K] LaurentSeries K)
variable (p : α → V) (q : α → W)

/-- Every odd proper subword, including reorderings, has a nonzero endpoint mass. -/
def ProperOddSubwords (w : List α) : Prop :=
  ∀ c : List α, c.Subperm w → 3 ≤ c.length → c.length < w.length →
    c.length % 2 = 1 → prop B (c.map p) ≠ 0

theorem proper_current_specializes
    (hpair : ∀ i j, CayleySoftRegular.Specializes (D (q i) (q j)) (B (p i) (p j)))
    {w c : List α} (hr : ProperOddSubwords B p w)
    (hc : c.Subperm w) (hlt : c.length < w.length) :
    CayleySoftRegular.Specializes (curr D (c.map q)) (curr B (c.map p)) := by
  apply current_specializes B D p q hpair c
  intro d hd h3 ho
  exact hr d (hd.subperm.trans hc) h3 (lt_of_le_of_lt hd.length_le hlt) ho

theorem numerator_specializes_proper
    (hpair : ∀ i j, CayleySoftRegular.Specializes (D (q i) (q j)) (B (p i) (p j)))
    (w : List α) (hr : ProperOddSubwords B p w) :
    CayleySoftRegular.Specializes (numer D (w.map q)) (numer B (w.map p)) := by
  apply numerator_specializes_of_children B D p q hpair w
  intro bs hbs b hb
  exact proper_current_specializes B D p q hpair hr
    (CayleyDegree.block_sublist hbs hb).subperm (length_lt_of_mem_oddSplits hbs hb)

theorem wt_specializes (bs : List (List α))
    (hc : ∀ b ∈ bs, CayleySoftRegular.Specializes (curr D (b.map q)) (curr B (b.map p))) :
    CayleySoftRegular.Specializes (wt D (bs.map (List.map q))) (wt B (bs.map (List.map p))) := by
  simp only [wt, List.length_map, List.map_map, Function.comp_def]
  exact specializes_mul (specializes_pow (specializes_neg specializes_one) _)
    (specializes_prod bs _ _ hc)

theorem phi_specializes
    (hpair : ∀ i j, CayleySoftRegular.Specializes (D (q i) (q j)) (B (p i) (p j)))
    (w : List α) (hr : OddChannels B p w) :
    CayleySoftRegular.Specializes (CayleyShuffleSplits.phi D (w.map q))
      (CayleyShuffleSplits.phi B (w.map p)) := by
  simp only [CayleyShuffleSplits.phi, cOS_map, List.map_map, Function.comp_def]
  apply specializes_sum
  intro bs hbs
  apply wt_specializes B D p q bs
  intro b hb
  apply current_specializes B D p q hpair b
  apply hr.mono B p
  have hf := flatten_of_mem_cOS hbs
  rw [← hf]
  exact (List.infix_of_mem_flatten hb).sublist

theorem u_specializes
    (hpair : ∀ i j, CayleySoftRegular.Specializes (D (q i) (q j)) (B (p i) (p j)))
    (w : List α) (hr : OddChannels B p w) :
    CayleySoftRegular.Specializes (CayleyShuffleSplits.u D (w.map q))
      (CayleyShuffleSplits.u B (w.map p)) := by
  by_cases hn : w = []
  · subst w
    simpa only [List.map_nil, CayleyShuffleSplits.u, ite_true] using (specializes_one (K := K))
  · simp only [CayleyShuffleSplits.u, List.map_eq_nil_iff, hn, ite_false]
    have htwo : CayleySoftRegular.Specializes (2 : LaurentSeries K) (2 : K) := by
      simpa only [one_add_one_eq_two] using specializes_add (specializes_one (K := K)) specializes_one
    exact specializes_mul htwo (phi_specializes B D p q hpair w hr)

theorem phi_odd_decompose (w : List V) (ho : w.length % 2 = 1) :
    CayleyShuffleSplits.phi B w = curr B w + ((oddSplits w).map (wt B)).sum := by
  unfold CayleyShuffleSplits.phi
  rw [((cOS_odd_perm w ho).map (wt B)).sum_eq]
  simp [wt]

/-- Only the whole-word current has a root pole in the shuffle character.
Multiplying by that actual root mass removes it before specialization. -/
theorem root_u_specializes
    (hpair : ∀ i j, CayleySoftRegular.Specializes (D (q i) (q j)) (B (p i) (p j)))
    (w : List α) (h3 : 3 ≤ w.length) (ho : w.length % 2 = 1)
    (hr : ProperOddSubwords B p w) (hz : prop B (w.map p) = 0)
    (hne : prop D (w.map q) ≠ 0) :
    CayleySoftRegular.Specializes (prop D (w.map q) * CayleyShuffleSplits.u D (w.map q))
      (-2 * numer B (w.map p)) := by
  have hnum := numerator_specializes_proper B D p q hpair w hr
  have hm := prop_specializes B D p q hpair w
  rw [hz] at hm
  have hrem : CayleySoftRegular.Specializes
      (((oddSplits w).map fun bs => wt D (bs.map (List.map q))).sum)
      (((oddSplits w).map fun bs => wt B (bs.map (List.map p))).sum) := by
    apply specializes_sum
    intro bs hbs
    apply wt_specializes B D p q bs
    intro b hb
    exact proper_current_specializes B D p q hpair hr
      (CayleyDegree.block_sublist hbs hb).subperm (length_lt_of_mem_oddSplits hbs hb)
  have hid : prop D (w.map q) * CayleyShuffleSplits.u D (w.map q) =
      -2 * numer D (w.map q) + 2 * (prop D (w.map q) *
        ((oddSplits w).map fun bs => wt D (bs.map (List.map q))).sum) := by
    rw [CayleyShuffleSplits.u, ite_eq_right (by simpa using (show w ≠ [] by intro h; simp [h] at h3)),
      phi_odd_decompose D (w.map q) (by simpa using ho),
      curr_of_length_ne_one D (by simp only [List.length_map]; omega),
      oddSplits_map, List.map_map]
    dsimp only [Function.comp_def]
    field_simp [hne]
  rw [hid]
  have htwo : CayleySoftRegular.Specializes (2 : LaurentSeries K) (2 : K) := by
    simpa only [one_add_one_eq_two] using specializes_add (specializes_one (K := K)) specializes_one
  have hh := specializes_add
    (specializes_mul (specializes_neg htwo) hnum)
    (specializes_mul htwo (specializes_mul hm hrem))
  simpa using hh

end Pairing

section Main
variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The actual on-shell Cayley numerator is primitive for every nonempty
shuffle split. Only proper odd channels of the physical endpoint are required. -/
theorem numerator_shuffle_zero (B : V →ₗ[K] V →ₗ[K] K) (p : α → V)
    (hsymm : ∀ x y, B x y = B y x) (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (hnd : (u ++ v).Nodup)
    (h3 : 3 ≤ (u ++ v).length) (ho : (u ++ v).length % 2 = 1)
    (hn : ∀ i ∈ u ++ v, B (p i) (p i) = 0)
    (hz : prop B ((u ++ v).map p) = 0)
    (hr : ∀ c : List α, c.Subperm (u ++ v) → 3 ≤ c.length →
      c.length < (u ++ v).length → c.length % 2 = 1 → prop B (c.map p) ≠ 0) :
    ((DiskKernelRows.shuffles u v).map fun r => numer B (r.map p)).sum = 0 := by
  let D := CayleyGramDeformation.metric B p
  let q : α → α → LaurentSeries K := CayleyGramDeformation.letter
  let M := prop D ((u ++ v).map q)
  have hp := CayleyGramDeformation.pair_specializes B p
  have hs := CayleyGramDeformation.metric_symmetric B p hsymm
  have hn' : ∀ x ∈ u.map q ++ v.map q, D x x = 0 := by
    intro x hx
    rw [← List.map_append] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact CayleyGramDeformation.letter_null B p i (hn i hi)
  have hcharacter := shuffle_character D hs (u.map q) (v.map q) hn'
    (by simpa only [← List.map_append] using CayleyGramDeformation.subwordReg B p (u ++ v) hnd)
  simp only [shSum, shuffles_map, List.map_map, Function.comp_def] at hcharacter
  have hleft : CayleySoftRegular.Specializes
      (M * ((DiskKernelRows.shuffles u v).map fun r => CayleyShuffleSplits.u D (r.map q)).sum)
      (-2 * ((DiskKernelRows.shuffles u v).map fun r => numer B (r.map p)).sum) := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    apply specializes_sum
    intro r hrsh
    have hperm := DiskKernelRows.perm_of_mem_shuffles u v r hrsh
    have hlen := hperm.length_eq
    have hprop : prop D (r.map q) = M := by
      dsimp [M]
      unfold prop total
      rw [(hperm.map q).sum_eq]
    rw [← hprop]
    apply root_u_specializes B D p q hp r (by omega) (by omega)
    · intro c hc hc3 hcl hco
      exact hr c (hc.trans hperm.subperm) hc3 (by omega) hco
    · unfold prop total at hz ⊢
      rwa [(hperm.map p).sum_eq]
    · exact CayleyGramDeformation.prop_ne_zero B p r (hperm.nodup_iff.mpr hnd) (by omega)
  have huReg : OddChannels B p u := by
    intro c hc hc3 hco
    apply hr c (hc.subperm.trans (List.sublist_append_left u v).subperm) hc3 _ hco
    have hvpos := List.length_pos_of_ne_nil hv
    have hle := hc.length_le
    simp only [List.length_append]
    omega
  have hvReg : OddChannels B p v := by
    intro c hc hc3 hco
    apply hr c (hc.subperm.trans (List.sublist_append_right u v).subperm) hc3 _ hco
    have hup := List.length_pos_of_ne_nil hu
    have hle := hc.length_le
    simp only [List.length_append]
    omega
  have hM : CayleySoftRegular.Specializes M (0 : K) := by
    have hh := prop_specializes B D p q hp (u ++ v)
    rwa [hz] at hh
  have heps : CayleySoftRegular.Specializes (eps (LaurentSeries K) (u.map q) (v.map q))
      (eps K (u.map p) (v.map p)) := by
    simp only [eps, List.length_map]
    split
    · exact specializes_neg specializes_one
    · exact specializes_one
  have hright := specializes_mul hM (specializes_mul
    (specializes_mul heps (u_specializes B D p q hp u huReg))
    (u_specializes B D p q hp v hvReg))
  rw [← hcharacter] at hright
  have hh := specializes_unique hleft hright
  simp only [zero_mul] at hh
  have htwo : (-2 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hh).resolve_left htwo

end Main

end
end YMEYM.ActualCayleyKK148
