import YMEYM.BGActualReference20261008
import Mathlib.Data.List.NodupEquivFin

/-! Exact finite basis words and permutations. The first domain word is not
silently rotated: the table and the Hamilton order are relabelled together. -/
noncomputable section
namespace YMEYM.KLTFiniteWords20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open YMEYM.ActualPeriodTransport20261007
open YMEYM.BGCommonPairDictionary20261008 YMEYM.BGRawPhase20261008
open YMEYM.BGActualReference20261008 YMEYM.DiskKernelRows

theorem finite_word_length {m : ℕ} (W : List ℕ) (hW : W.Perm (domainWord m)) :
    W.length = m+2 := by simpa [domainWord] using hW.length_eq

theorem finite_word_bounds {m : ℕ} (W : List ℕ) (hW : W.Perm (domainWord m))
    (i : ℕ) (hi : i ∈ W) : 1 ≤ i ∧ i < m+3 := by
  have h := List.mem_range'_1.mp (hW.mem_iff.mp hi)
  omega

def wordPoint {m : ℕ} (W : List ℕ) (hW : W.Perm (domainWord m))
    (a : CommonPoint m) : CommonPoint m :=
  ⟨W.get ⟨a.val, by rw [finite_word_length W hW]; exact a.isLt⟩ - 1, by
    have hb := finite_word_bounds W hW _
      (List.get_mem W ⟨a.val, by rw [finite_word_length W hW]; exact a.isLt⟩)
    omega⟩

theorem wordPoint_label {m : ℕ} (W : List ℕ) (hW : W.Perm (domainWord m))
    (a : CommonPoint m) :
    finiteLabel (wordPoint W hW a) =
      W.get ⟨a.val, by rw [finite_word_length W hW]; exact a.isLt⟩ := by
  let i : Fin W.length := ⟨a.val, by rw [finite_word_length W hW]; exact a.isLt⟩
  change W.get i - 1 + 1 = W.get i
  have hb := finite_word_bounds W hW _ (List.get_mem W i)
  omega

theorem wordPoint_bijective {m : ℕ} (W : List ℕ) (hW : W.Perm (domainWord m)) :
    Function.Bijective (wordPoint W hW) := by
  have hnd : W.Nodup := hW.nodup_iff.mpr (domainWord_nodup m)
  constructor
  · intro a b hab
    have he := congrArg finiteLabel hab
    simp only [wordPoint_label] at he
    have hi := hnd.get_inj_iff.mp he
    exact Fin.ext (congrArg (fun k : Fin W.length => k.val) hi)
  · intro b
    have hm : finiteLabel b ∈ W := by
      apply hW.mem_iff.mpr
      simp only [domainWord, List.mem_range'_1, finiteLabel]
      constructor <;> omega
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    refine ⟨⟨i.val, by rw [← finite_word_length W hW]; exact i.isLt⟩, ?_⟩
    apply finiteLabel_injective
    simpa only [wordPoint_label] using hi

def wordOrder {m : ℕ} (W : List ℕ) (hW : W.Perm (domainWord m)) :
    Equiv.Perm (CommonPoint m) := Equiv.ofBijective _ (wordPoint_bijective W hW)

theorem integrandWord_wordOrder {m : ℕ} (W : List ℕ) (hW : W.Perm (domainWord m)) :
    integrandWord (wordOrder W hW) = W := by
  apply List.ext_getElem
  · simp only [integrandWord, List.length_ofFn, finite_word_length W hW]
  · intro i hi hj
    simp only [integrandWord, List.getElem_ofFn, wordOrder, Equiv.ofBijective_apply,
      wordPoint_label, List.get_eq_getElem]

theorem basis_domain_perm {m : ℕ} (β : List ℕ) (hβ : β ∈ columns (m+3)) :
    (1 :: β ++ [m+2]).Perm (domainWord m) := by
  rw [canonical_domainWord]
  exact ((List.mem_permutations'.mp hβ).append_right [m+2]).cons 1

theorem basis_PT_perm {m : ℕ} (γ : List ℕ) (hγ : γ ∈ columns (m+3)) :
    ((m+2) :: 1 :: γ).Perm (domainWord m) := by
  have h := ((List.mem_permutations'.mp hγ).cons 1).cons (m+2)
  apply h.trans
  have hr : List.range' 1 (m+1) = 1 :: hardLabels (m+3) := by
    simp only [hardLabels, show m+3-3=m by omega]
    rw [List.range'_succ]
  have hp := integrandWord_perm (canonicalQ m)
  rwa [canonical_integrandWord, hr] at hp

def basisRowOrder {m : ℕ} (β : List ℕ) (hβ : β ∈ columns (m+3)) :
    Equiv.Perm (CommonPoint m) := wordOrder _ (basis_domain_perm β hβ)

def basisPTOrder {m : ℕ} (γ : List ℕ) (hγ : γ ∈ columns (m+3)) :
    Equiv.Perm (CommonPoint m) := wordOrder _ (basis_PT_perm γ hγ)

theorem basisRowOrder_word {m : ℕ} (β : List ℕ) (hβ : β ∈ columns (m+3)) :
    integrandWord (basisRowOrder β hβ) = 1 :: β ++ [m+2] :=
  integrandWord_wordOrder _ _

theorem basisPTOrder_word {m : ℕ} (γ : List ℕ) (hγ : γ ∈ columns (m+3)) :
    integrandWord (basisPTOrder γ hγ) = (m+2) :: 1 :: γ :=
  integrandWord_wordOrder _ _

/-- Unused Nat labels are fixed. This is a total injective extension, not a
momentum completion or a cyclic current identity. -/
def natRelabel {m : ℕ} (ρ : Equiv.Perm (CommonPoint m)) (i : ℕ) : ℕ :=
  if hi : 1 ≤ i ∧ i < m+3 then finiteLabel (ρ ⟨i-1, by omega⟩) else i

theorem natRelabel_finite {m : ℕ} (ρ : Equiv.Perm (CommonPoint m)) (a : CommonPoint m) :
    natRelabel ρ (finiteLabel a) = finiteLabel (ρ a) := by
  rw [natRelabel, dite_eq_left (by dsimp [finiteLabel]; constructor <;> omega)]
  simp only [finiteLabel, Nat.add_sub_cancel]

theorem natRelabel_injective {m : ℕ} (ρ : Equiv.Perm (CommonPoint m)) :
    Function.Injective (natRelabel ρ) := by
  intro i j hij
  unfold natRelabel at hij
  split_ifs at hij with hi hj hj
  · have he := ρ.injective (finiteLabel_injective hij)
    have hv := congrArg (fun a : CommonPoint m => a.val) he
    change i-1=j-1 at hv
    omega
  · have hp := (ρ ⟨i-1, by omega⟩).isLt
    dsimp [finiteLabel] at hij
    omega
  · have hp := (ρ ⟨j-1, by omega⟩).isLt
    dsimp [finiteLabel] at hij
    omega
  · exact hij

theorem natRelabel_word {m : ℕ} (ρ Q : Equiv.Perm (CommonPoint m)) :
    (integrandWord Q).map (natRelabel ρ) = integrandWord (Q.trans ρ) := by
  simp only [integrandWord, List.map_ofFn, Function.comp_def, natRelabel_finite,
    Equiv.trans_apply]

theorem natRelabel_domain {m : ℕ} (ρ : Equiv.Perm (CommonPoint m)) :
    (domainWord m).map (natRelabel ρ) = integrandWord ρ := by
  rw [← ofFn_finiteLabel]
  simp only [List.map_ofFn, Function.comp_def, natRelabel_finite, integrandWord]

def relabelTable {m : ℕ} (ρ : Equiv.Perm (CommonPoint m)) (q : CommonParameter m) :
    CommonParameter m := fun ab => commonCoupling q (ρ ab.val.1) (ρ ab.val.2)

theorem relabelTable_smul {m : ℕ} (ρ : Equiv.Perm (CommonPoint m))
    (c : ℂ) (q : CommonParameter m) : relabelTable ρ (c • q) = c • relabelTable ρ q := by
  funext ab
  exact commonCoupling_smul c q _ _

theorem relabelTable_coupling {m : ℕ} (ρ : Equiv.Perm (CommonPoint m))
    (q : CommonParameter m) (a b : CommonPoint m) :
    commonCoupling (relabelTable ρ q) a b = commonCoupling q (ρ a) (ρ b) := by
  unfold commonCoupling
  by_cases hab : a < b
  · rw [dite_eq_left hab]
    rfl
  · rw [dite_eq_right hab]
    by_cases hba : b < a
    · rw [dite_eq_left hba]
      exact commonCoupling_symm q _ _
    · rw [dite_eq_right hba]
      have he : a=b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
      subst b
      exact (commonCoupling_self q _).symm

theorem relabelTable_BG_agree {m : ℕ} (ρ : Equiv.Perm (CommonPoint m))
    (q : CommonParameter m) :
    YMEYM.BGRightCut140.AgreeOn (bgTable (relabelTable ρ q))
      (YMEYM.BGLabelTransport144.pullback (natRelabel ρ) (bgTable q)) (domainWord m) := by
  intro i hi j hj
  have hbi := finite_word_bounds (domainWord m) (.refl _) i hi
  have hbj := finite_word_bounds (domainWord m) (.refl _) j hj
  let a : CommonPoint m := ⟨i-1, by omega⟩
  let b : CommonPoint m := ⟨j-1, by omega⟩
  have hei : finiteLabel a=i := by dsimp [finiteLabel,a]; omega
  have hej : finiteLabel b=j := by dsimp [finiteLabel,b]; omega
  rw [← hei, ← hej, bgTable_sp_points, YMEYM.BGLabelTransport144.sp_pullback,
    natRelabel_finite, natRelabel_finite, bgTable_sp_points, relabelTable_coupling]

theorem rawBGPair_relabel {m : ℕ} (ρ Q : Equiv.Perm (CommonPoint m))
    (q : CommonParameter m) :
    rawBGPair (relabelTable ρ q) Q =
      (rawPhase m * (YMEYM.DiskPeriodBG.numer (bgTable q) (integrandWord ρ)
        (integrandWord (Q.trans ρ))).1,
       rawPhase m * (YMEYM.DiskPeriodBG.numer (bgTable q) (integrandWord ρ)
        (integrandWord (Q.trans ρ))).2) := by
  rw [rawBGPair, YMEYM.BGRecursiveLowerDictionary20261008.numer_congr_on _ _ _ _
    (relabelTable_BG_agree ρ q),
    YMEYM.BGLabelTransport144.numer_pullback _ (natRelabel_injective ρ),
    natRelabel_domain, natRelabel_word]

end YMEYM.KLTFiniteWords20261008
