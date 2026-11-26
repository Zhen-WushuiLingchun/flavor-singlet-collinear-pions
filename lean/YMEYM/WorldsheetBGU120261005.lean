import YMEYM.DiskCorrectionShuffle
import YMEYM.WorldsheetFiveBCJ20261005
import Mathlib.Algebra.Polynomial.Coeff

/-! U(1) for the actual 029 BG numerator, using the proved all-length 044
shuffle theorems. The five-point dictionary fixes P=(1,2,3,4,5), Q last=5.
Polynomial expressions below only encode the stored pair (weight 0, stripped
weight 2); they do not define another amplitude or assert a full BG germ. -/

namespace YMEYM.WorldsheetBGU120261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.DiskKernelRows YMEYM.DiskPeriodBG
open YMEYM.WorldsheetBCJPT20261005 YMEYM.WorldsheetGaugeChain20261005
open YMEYM.WorldsheetFiveBCJ20261005

theorem singleton_shuffle_positional {ι : Type*} (x : ι) (W : List ι) :
    shuffles [x] W = (positionalCuts W).map (fun p => p.1++x::p.2) := by
  induction W with
  | nil => rfl
  | cons b bs ih =>
    simp only [shuffles_cons_cons,shuffles_nil_left,List.map_cons,List.map_nil,
      List.singleton_append,positionalCuts,List.map_map,Function.comp_def,ih]
    rfl

theorem singleton_shuffle_full {ι : Type*} (x first : ι) (M : List ι) :
    shuffles [x] (first::M) =
      (x::first::M)::(positionalCuts M).map (fun p => first::(p.1++x::p.2)) := by
  rw [singleton_shuffle_positional]
  simp [positionalCuts,List.map_map,Function.comp_def]

section BG
variable {K : Type*} [Field K]

theorem numer_fullInsertion_leading (s : ℕ → ℕ → K) (A : List ℕ)
    (x first : ℕ) (M : List ℕ) :
    (numer s A (x::first::M)).1+
      ((positionalCuts M).map (fun p => (numer s A (first::(p.1++x::p.2))).1)).sum=0 := by
  have h := YMEYM.DiskLeadingShuffle.numer_leading_shuffle s A [x] (first::M)
    (by simp) (by simp)
  simpa only [singleton_shuffle_full,List.map_cons,List.map_map,Function.comp_def,
    List.sum_cons] using h

theorem numer_fullInsertion_correction (s : ℕ → ℕ → K) (A : List ℕ)
    (x first : ℕ) (M : List ℕ) :
    (numer s A (x::first::M)).2+
      ((positionalCuts M).map (fun p => (numer s A (first::(p.1++x::p.2))).2)).sum=0 := by
  have h := YMEYM.DiskCorrectionShuffle.numer_correction_shuffle s A [x] (first::M)
    (by simp) (by simp)
  simpa only [singleton_shuffle_full,List.map_cons,List.map_map,Function.comp_def,
    List.sum_cons] using h

/-- Literal index dictionary: finite chart indices 0,1,2,3 are legs 1,2,3,4. -/
def sourceLabel (i : Fin 4) : ℕ := i.val+1
def hardLabel (i : Fin 3) : ℕ := sourceLabel (hardEmbed i)

theorem sourceLabel_soft : sourceLabel 1=2 := rfl
theorem hardLabel_values : (hardLabel 0,hardLabel 1,hardLabel 2)=(1,3,4) := by
  norm_num [hardLabel,hardEmbed,sourceLabel]

theorem source_beforeWord (first : Fin 3) (M : List (Fin 3)) :
    (beforeWord first M).map sourceLabel = 2::hardLabel first::M.map hardLabel := by
  simp [beforeWord,List.map_map,Function.comp_def,hardLabel,sourceLabel]

theorem source_afterWord (first : Fin 3) (p : List (Fin 3) × List (Fin 3)) :
    (afterWord first p).map sourceLabel =
      hardLabel first::(p.1.map hardLabel++2::p.2.map hardLabel) := by
  simp only [afterWord,List.map_cons,List.map_append,List.map_map,
    Function.comp_def,sourceLabel_soft]
  rfl

theorem source_word_perm (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) :
    (W.map sourceLabel).Perm [1,2,3,4] := by
  simpa [sourceLabel] using hW.map sourceLabel

/-- The existing 24-word list coverage with explicit hard-order and slot witnesses. -/
theorem full_dictionary_extract (W : List (Fin 4)) (hW : W.Perm [0,1,2,3]) :
    ∃ first : Fin 3, ∃ M : List (Fin 3), (first::M).Perm [0,1,2] ∧
      (W=beforeWord first M ∨ ∃ p ∈ positionalCuts M, W=afterWord first p) := by
  have hmem := all_words_row_coverage W hW
  simp only [dictionaryWords,List.mem_flatMap] at hmem
  rcases hmem with ⟨H,hH,hslot⟩
  cases H with
  | nil => simp only [List.not_mem_nil] at hslot
  | cons first M =>
    refine ⟨first,M,?_,?_⟩
    · simpa only [List.mem_permutations'] using hH
    · simp only [List.mem_cons,List.mem_map] at hslot
      rcases hslot with h | ⟨p,hp,heq⟩
      · exact Or.inl h
      · exact Or.inr ⟨p,hp,heq.symm⟩

theorem row_slot_count (first : Fin 3) (M : List (Fin 3))
    (hp : (first::M).Perm [0,1,2]) :
    (beforeWord first M::(positionalCuts M).map (afterWord first)).length=4 := by
  have hlen := hp.length_eq
  simp only [List.length_cons,List.length_nil] at hlen
  rw [List.length_cons,List.length_map,positionalCuts_length]
  omega

theorem five_BG_U1_weight0 (s : ℕ → ℕ → K) (first : Fin 3) (M : List (Fin 3)) :
    (numer s [1,2,3,4] ((beforeWord first M).map sourceLabel)).1+
      ((positionalCuts M).map (fun p =>
        (numer s [1,2,3,4] ((afterWord first p).map sourceLabel)).1)).sum=0 := by
  have h := numer_fullInsertion_leading s [1,2,3,4] 2 (hardLabel first) (M.map hardLabel)
  simpa only [source_beforeWord,source_afterWord,positionalCuts_map,List.map_map,
    Function.comp_def] using h

theorem five_BG_U1_weight2_stripped (s : ℕ → ℕ → K)
    (first : Fin 3) (M : List (Fin 3)) :
    (numer s [1,2,3,4] ((beforeWord first M).map sourceLabel)).2+
      ((positionalCuts M).map (fun p =>
        (numer s [1,2,3,4] ((afterWord first p).map sourceLabel)).2)).sum=0 := by
  have h := numer_fullInsertion_correction s [1,2,3,4] 2 (hardLabel first) (M.map hardLabel)
  simpa only [source_beforeWord,source_afterWord,positionalCuts_map,List.map_map,
    Function.comp_def] using h

theorem five_BG_U1_weight2 (s : ℕ → ℕ → K) (zeta phase : K)
    (first : Fin 3) (M : List (Fin 3)) :
    phase*zeta*(numer s [1,2,3,4] ((beforeWord first M).map sourceLabel)).2+
      ((positionalCuts M).map (fun p => phase*zeta*
        (numer s [1,2,3,4] ((afterWord first p).map sourceLabel)).2)).sum=0 := by
  rw [List.sum_map_mul_left,← mul_add,five_BG_U1_weight2_stripped s first M,mul_zero]

theorem five_BG_U1_weight0_phase (s : ℕ → ℕ → K) (phase : K)
    (first : Fin 3) (M : List (Fin 3)) :
    phase*(numer s [1,2,3,4] ((beforeWord first M).map sourceLabel)).1+
      ((positionalCuts M).map (fun p => phase*
        (numer s [1,2,3,4] ((afterWord first p).map sourceLabel)).1)).sum=0 := by
  rw [List.sum_map_mul_left,← mul_add,five_BG_U1_weight0 s first M,mul_zero]

/-- Weight 1 is zero in the literal polynomial encoding of the stored 029 pair. -/
theorem numer_pair_encoding_weight1 (s : ℕ → ℕ → K) (A B : List ℕ) (zeta : K) :
    (Polynomial.C (numer s A B).1+
      Polynomial.X^2*Polynomial.C (zeta*(numer s A B).2)).coeff 1=0 := by
  simp only [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow]
  norm_num

theorem numer_pair_encoding_weight0 (s : ℕ → ℕ → K) (A B : List ℕ) (zeta : K) :
    (Polynomial.C (numer s A B).1+
      Polynomial.X^2*Polynomial.C (zeta*(numer s A B).2)).coeff 0=(numer s A B).1 := by
  simp only [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow]
  norm_num

theorem numer_pair_encoding_weight2 (s : ℕ → ℕ → K) (A B : List ℕ) (zeta : K) :
    (Polynomial.C (numer s A B).1+
      Polynomial.X^2*Polynomial.C (zeta*(numer s A B).2)).coeff 2=zeta*(numer s A B).2 := by
  simp only [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow]
  norm_num

theorem five_BG_U1_weight1 (s : ℕ → ℕ → K) (zeta phase : K)
    (first : Fin 3) (M : List (Fin 3)) :
    phase*(Polynomial.C (numer s [1,2,3,4] ((beforeWord first M).map sourceLabel)).1+
      Polynomial.X^2*Polynomial.C
        (zeta*(numer s [1,2,3,4] ((beforeWord first M).map sourceLabel)).2)).coeff 1+
    ((positionalCuts M).map (fun p => phase*
      (Polynomial.C (numer s [1,2,3,4] ((afterWord first p).map sourceLabel)).1+
        Polynomial.X^2*Polynomial.C
          (zeta*(numer s [1,2,3,4] ((afterWord first p).map sourceLabel)).2)).coeff 1)).sum=0 := by
  simp only [numer_pair_encoding_weight1,mul_zero,List.map_const',List.sum_replicate,
    nsmul_zero,add_zero]

end BG
end
end YMEYM.WorldsheetBGU120261005
