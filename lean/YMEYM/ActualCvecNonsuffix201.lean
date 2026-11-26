import YMEYM.CayleyPoleFactorization
import YMEYM.BGSuffixCutSupport174
import YMEYM.BGCutWordDictionary177
import YMEYM.DiskSource
import YMEYM.DiskShiftFamily

/-! Literal Cayley numerator regularity on a nonsupported marked suffix. -/
set_option autoImplicit false
namespace YMEYM.ActualCvecNonsuffix201
noncomputable section
open CayleyTrees ChiralSoftRegular CayleySoftRegular CayleyPoleFactorization
open DiskKernelRows BGSuffixCutSupport174 BGCutWordDictionary177

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every odd positional Cayley denominator is regular when the only
excluded channel is a marked terminal word that is not a suffix.  The
`List.infix_map_iff` step needs no injectivity of the momentum labels. -/
theorem intervalGood_of_nonsuffix (G : Matrix ι ι K)
    (ℓ : ℕ → ι → PowerSeries K) (B I : List ℕ) (a : ℕ)
    (hnd : (B ++ [a]).Nodup)
    (hno : ¬ (B.drop (B.length - I.length)).Perm I)
    (hother : ∀ T : List ℕ, T.IsInfix (B ++ [a]) →
      3 ≤ T.length → T.length ≤ (B ++ [a]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [a]) →
      prop (Matrix.toBilin' G) ((T.map ℓ).map atZero) ≠ 0) :
    IntervalGood G ((B ++ [a]).map ℓ) (((B ++ [a]).map ℓ).length - 2) := by
  have hnoSuffix : ¬ ∃ X R : List ℕ, B = X ++ R ∧ R.Perm I := by
    intro he
    exact hno ((suffix_perm_iff B I).mpr he)
  have hnoInfix : ¬ ∃ T : List ℕ,
      T.IsInfix (B ++ [a]) ∧ T.Perm (I ++ [a]) :=
    no_infix_perm_of_no_suffix B I a hnd hnoSuffix
  intro c hc h3 hlen hodd
  obtain ⟨T, hT, rfl⟩ := List.infix_map_iff.mp hc
  have hnot : ¬ T.Perm (I ++ [a]) := by
    intro hp
    exact hnoInfix ⟨T, hT, hp⟩
  have hTlen : T.length ≤ (B ++ [a]).length - 2 := by
    simpa only [List.length_map] using hlen
  have hT3 : 3 ≤ T.length := by simpa only [List.length_map] using h3
  have hTodd : Odd T.length := by simpa only [List.length_map] using hodd
  exact hother T hT hT3 hTlen hTodd hnot

/-- The actual 026 Cayley numerator has a finite endpoint value on a
nonsupported marked suffix, even if the complete root channel vanishes. -/
theorem numerator_specializes_nonsuffix (G : Matrix ι ι K)
    (ℓ : ℕ → ι → PowerSeries K) (B I : List ℕ) (a : ℕ)
    (hnd : (B ++ [a]).Nodup)
    (hno : ¬ (B.drop (B.length - I.length)).Perm I)
    (hother : ∀ T : List ℕ, T.IsInfix (B ++ [a]) →
      3 ≤ T.length → T.length ≤ (B ++ [a]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [a]) →
      prop (Matrix.toBilin' G) ((T.map ℓ).map atZero) ≠ 0) :
    CayleySoftRegular.Specializes
      (numer (metric G) (((B ++ [a]).map ℓ).map lift))
      (numer (Matrix.toBilin' G) (((B ++ [a]).map ℓ).map atZero)) := by
  exact numerator_specializes_infix G _
    (intervalGood_of_nonsuffix G ℓ B I a hnd hno hother)

/-- A simple marked-channel zero multiplies the regular actual numerator
to zero; no residue or regularity is postulated as an input. -/
theorem scaled_numerator_specializes_zero (G : Matrix ι ι K)
    (ℓ : ℕ → ι → PowerSeries K) (B I : List ℕ) (a : ℕ)
    (U : PowerSeries K)
    (hnd : (B ++ [a]).Nodup)
    (hno : ¬ (B.drop (B.length - I.length)).Perm I)
    (hother : ∀ T : List ℕ, T.IsInfix (B ++ [a]) →
      3 ≤ T.length → T.length ≤ (B ++ [a]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [a]) →
      prop (Matrix.toBilin' G) ((T.map ℓ).map atZero) ≠ 0) :
    CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U) *
        numer (metric G) (((B ++ [a]).map ℓ).map lift)) 0 := by
  have hd : CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U)) (0 : K) :=
    ⟨PowerSeries.X * U, rfl, by simp⟩
  have hn := numerator_specializes_nonsuffix G ℓ B I a hnd hno hother
  simpa only [zero_mul] using specializes_mul hd hn

private theorem column_root_nodup (n : ℕ) (hn : 4 ≤ n)
    (β : List ℕ) (hβ : β ∈ columns n) :
    (1 :: β ++ [n - 1]).Nodup := by
  have hp : β.Perm (hardLabels n) := List.mem_permutations'.mp hβ
  have hnd : β.Nodup := hp.symm.nodup List.nodup_range'
  have h1 : 1 ∉ β := by
    intro he
    have hh := List.mem_range'_1.mp (hp.mem_iff.mp he)
    omega
  have ha : n - 1 ∉ β := by
    intro he
    have hh := List.mem_range'_1.mp (hp.mem_iff.mp he)
    omega
  change (1 :: (β ++ [n - 1])).Nodup
  exact List.nodup_cons.mpr ⟨by
    intro he
    rcases List.mem_append.mp he with he | he
    · exact h1 he
    · have he' := List.mem_singleton.mp he
      omega,
    hnd.append (by simp) (by simpa using ha)⟩

private theorem root_nonsuffix_of_column_nonsuffix (n : ℕ)
    (β I : List ℕ) (hβ : β ∈ columns n)
    (hsub : I.Subperm (hardLabels n))
    (hno : ¬ (β.drop (β.length - I.length)).Perm I) :
    ¬ ((1 :: β).drop ((1 :: β).length - I.length)).Perm I := by
  have hβp : β.Perm (hardLabels n) := List.mem_permutations'.mp hβ
  have hlen : I.length ≤ β.length := by
    have hi := hsub.length_le
    have hb := hβp.length_eq
    omega
  have he : (1 :: β).length - I.length = (β.length - I.length) + 1 := by
    simp only [List.length_cons]
    omega
  simpa only [he, List.drop_succ_cons] using hno

/-- The nonsupported actual column has a regular Cayley numerator at the
endpoint.  The only denominator assumptions concern genuine proper odd
subwords of the root-last word `1 :: β ++ [n-1]`. -/
theorem actual_column_numerator_specializes (G : Matrix ι ι K)
    (ℓ : ℕ → ι → PowerSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β I : List ℕ) (hβ : β ∈ columns n)
    (_hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hno : ¬ (β.drop (β.length - I.length)).Perm I)
    (hother : ∀ T : List ℕ, T.IsInfix (1 :: β ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: β ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      prop (Matrix.toBilin' G) ((T.map ℓ).map atZero) ≠ 0) :
    CayleySoftRegular.Specializes
      (numer (metric G) (((1 :: β ++ [n - 1]).map ℓ).map lift))
      (numer (Matrix.toBilin' G) (((1 :: β ++ [n - 1]).map ℓ).map atZero)) := by
  exact numerator_specializes_nonsuffix G ℓ (1 :: β) I (n - 1)
    (column_root_nodup n hn β hβ)
    (root_nonsuffix_of_column_nonsuffix n β I hβ hsub hno) hother

/-- Hence a marked channel `X*U` has zero scaled residue in every
nonsupported actual Cayley column. -/
theorem actual_column_scaled_zero (G : Matrix ι ι K)
    (ℓ : ℕ → ι → PowerSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β I : List ℕ) (hβ : β ∈ columns n)
    (_hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hno : ¬ (β.drop (β.length - I.length)).Perm I)
    (U : PowerSeries K)
    (hother : ∀ T : List ℕ, T.IsInfix (1 :: β ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: β ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      prop (Matrix.toBilin' G) ((T.map ℓ).map atZero) ≠ 0) :
    CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U) *
        numer (metric G) (((1 :: β ++ [n - 1]).map ℓ).map lift)) 0 := by
  exact scaled_numerator_specializes_zero G ℓ (1 :: β) I (n - 1) U
    (column_root_nodup n hn β hβ)
    (root_nonsuffix_of_column_nonsuffix n β I hβ hsub hno) hother

section CvecDictionary
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The actual 029 equal-split `Cvec` is precisely the root-last Cayley
numerator of the labeled word when the left half-parent leg agrees. -/
theorem Cvec_eq_label_numer (B : LinearMap.BilinForm K V)
    (v : ℕ → V) (P : V) (n : ℕ) (β : List ℕ)
    (hhalf : (1 / 2 : K) • P = v (n - 1)) :
    DiskSource.Cvec B v P n β =
      numer B ((1 :: β ++ [n - 1]).map v) := by
  unfold DiskSource.Cvec CayleyTrees.amplitude
  simp only [List.map_cons, List.map_append,
    List.cons_append, List.append_assoc]
  rw [hhalf]
  simp only [List.nil_append, List.map_nil]
  have hw : v 1 :: (β.map v ++ [v (n - 1), v (n - 1)]) =
      ((v 1 :: β.map v) ++ [v (n - 1)]) ++ [v (n - 1)] := by
    simp [List.append_assoc]
  rw [hw, List.dropLast_concat]
  simp

end CvecDictionary

private instance instCharZeroLaurent [CharZero K] : CharZero (LaurentSeries K) :=
  (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance

/-- The nonsupported actual `Cvec` column has no marked-channel pole.  Its
deformed hard legs and parent are literal power-series lifts; the half-parent
identity is the sole dictionary needed to identify `Cvec` with its root-last
numerator. -/
theorem actual_Cvec_nonsuffix_scaled_zero [CharZero K]
    (G : Matrix ι ι K) (ℓ : ℕ → ι → PowerSeries K)
    (Q : ι → LaurentSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β I : List ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hno : ¬ (β.drop (β.length - I.length)).Perm I)
    (hhalf : (1 / 2 : LaurentSeries K) • Q = lift (ℓ (n - 1)))
    (U : PowerSeries K)
    (hother : ∀ T : List ℕ, T.IsInfix (1 :: β ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: β ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      prop (Matrix.toBilin' G) ((T.map ℓ).map atZero) ≠ 0) :
    CayleySoftRegular.Specializes
      (inclusion (PowerSeries.X * U) *
        DiskSource.Cvec (metric G) (fun i => lift (ℓ i)) Q n β) 0 := by
  rw [Cvec_eq_label_numer (metric G) (fun i => lift (ℓ i)) Q n β hhalf]
  simpa only [List.map_map, Function.comp_def] using
    actual_column_scaled_zero G ℓ n hn β I hβ hI hsub hno U hother

/-- The cut factor can be taken to be the actual Cayley propagator of the
mapped marked word.  The cut equation is a concrete equality of this
propagator with `X*U`, not a no-pole or zero-residue premise. -/
theorem actual_Cvec_nonsuffix_cut_zero [CharZero K]
    (G : Matrix ι ι K) (ℓ : ℕ → ι → PowerSeries K)
    (Q : ι → LaurentSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β I : List ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hno : ¬ (β.drop (β.length - I.length)).Perm I)
    (hhalf : (1 / 2 : LaurentSeries K) • Q = lift (ℓ (n - 1)))
    (U : PowerSeries K)
    (hcut : prop (metric G) (((I ++ [n - 1]).map ℓ).map lift) =
      inclusion (PowerSeries.X * U))
    (hother : ∀ T : List ℕ, T.IsInfix (1 :: β ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: β ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      prop (Matrix.toBilin' G) ((T.map ℓ).map atZero) ≠ 0) :
    CayleySoftRegular.Specializes
      (prop (metric G) (((I ++ [n - 1]).map ℓ).map lift) *
        DiskSource.Cvec (metric G) (fun i => lift (ℓ i)) Q n β) 0 := by
  rw [hcut]
  exact actual_Cvec_nonsuffix_scaled_zero G ℓ Q n hn β I hβ hI hsub hno
    hhalf U hother

omit [Fintype ι] [DecidableEq ι] in
private theorem label_root_eq_diskWordS_dropLast [CharZero K]
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K)
    (n : ℕ) (hn : 4 ≤ n) (β : List ℕ) (hβ : β ∈ columns n) :
    ((1 :: β ++ [n - 1]).map (DiskShiftFamily.legS q Q n)) =
      (DiskShiftFamily.diskWordS q Q β).dropLast := by
  have h1 : DiskShiftFamily.legS q Q n 1 = q 1 := by
    have hh : 1 ≤ 1 ∧ 1 ≤ n - 2 := by omega
    simp [DiskShiftFamily.legS, hh]
  have ha : DiskShiftFamily.legS q Q n (n - 1) =
      DiskShiftFamily.halfVec Q := by
    have hh : ¬ (1 ≤ n - 1 ∧ n - 1 ≤ n - 2) := by omega
    unfold DiskShiftFamily.legS
    rw [ite_eq_right hh, ite_eq_left (Or.inl rfl)]
  have hm : β.map (DiskShiftFamily.legS q Q n) = β.map q := by
    apply List.map_congr_left
    intro i hi
    have hp : β.Perm (hardLabels n) := List.mem_permutations'.mp hβ
    have hb := List.mem_range'_1.mp (hp.mem_iff.mp hi)
    have hh : 1 ≤ i ∧ i ≤ n - 2 := by omega
    simp [DiskShiftFamily.legS, hh]
  simp only [List.map_cons, List.map_append, h1, hm, ha,
    DiskShiftFamily.diskWordS]
  have hw : q 1 :: (β.map q ++ [DiskShiftFamily.halfVec Q,
      DiskShiftFamily.halfVec Q]) =
      (q 1 :: (β.map q ++ [DiskShiftFamily.halfVec Q])) ++
        [DiskShiftFamily.halfVec Q] := by simp [List.append_assoc]
  have hdrop : (q 1 :: (β.map q ++ [DiskShiftFamily.halfVec Q,
      DiskShiftFamily.halfVec Q])).dropLast =
      q 1 :: (β.map q ++ [DiskShiftFamily.halfVec Q]) := by
    rw [hw, List.dropLast_concat]
  simpa only [List.map_nil, List.append_nil, List.nil_append,
    List.cons_append] using hdrop.symm

/-- Exact 031 equal-split path version of the actual non-supported `Cvec`
cut: the marked propagator is built from `legS`, and the column is the 029
`DiskSource.Cvec` of its hard lifts and half-parent lift. -/
theorem actual_equal_split_Cvec_nonsuffix_cut_zero [CharZero K]
    (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (hn : 4 ≤ n)
    (β I : List ℕ) (hβ : β ∈ columns n)
    (hI : I ≠ []) (hsub : I.Subperm (hardLabels n))
    (hno : ¬ (β.drop (β.length - I.length)).Perm I)
    (U : PowerSeries K)
    (hcut : prop (metric G)
      (((I ++ [n - 1]).map (DiskShiftFamily.legS q Q n)).map lift) =
        inclusion (PowerSeries.X * U))
    (hother : ∀ T : List ℕ, T.IsInfix (1 :: β ++ [n - 1]) →
      3 ≤ T.length → T.length ≤ (1 :: β ++ [n - 1]).length - 2 →
      Odd T.length → ¬ T.Perm (I ++ [n - 1]) →
      prop (Matrix.toBilin' G)
        ((T.map (DiskShiftFamily.legS q Q n)).map atZero) ≠ 0) :
    CayleySoftRegular.Specializes
      (prop (metric G)
          (((I ++ [n - 1]).map (DiskShiftFamily.legS q Q n)).map lift) *
        DiskSource.Cvec (metric G) (fun i => lift (q i)) (lift Q) n β) 0 := by
  have hz := actual_column_scaled_zero G (DiskShiftFamily.legS q Q n)
    n hn β I hβ hI hsub hno U hother
  rw [hcut]
  convert hz using 1
  have hw := label_root_eq_diskWordS_dropLast q Q n hn β hβ
  rw [DiskSource.Cvec_eq_amplitude,
    ← DiskShiftFamily.diskWordS_lift q Q β]
  unfold CayleyTrees.amplitude
  rw [← List.map_dropLast, ← hw]

end
end YMEYM.ActualCvecNonsuffix201
