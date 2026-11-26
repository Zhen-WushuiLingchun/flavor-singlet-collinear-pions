import YMEYM.ConservingParentPairing
import YMEYM.CayleyAllDomain
import YMEYM.CayleyPionLimit

/-! A concrete conserving Laurent path for the all-size endpoint family. -/
set_option autoImplicit false
namespace YMEYM.CayleyConservingPath
noncomputable section
open CayleyTrees CayleySoftRegular CayleyGramWords ConservingParentPairing
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basePoint : Option ι → (ι → ℚ)
  | none => 0
  | some k => CayleyGramFamily.basis k

def metric (i j : ι) : LinearMap.BilinForm (LaurentSeries ℚ) (Option ι → LaurentSeries ℚ) :=
  ConservingGramMetric.metric (CayleyGramFamily.metric i j) basePoint (some i) (some j)

def parent : Option ι → LaurentSeries ℚ := ConservingGramMetric.parent

def momentum : Label ι → (Option ι → LaurentSeries ℚ)
  | .soft => ConservingGramMetric.letter none
  | .hard k => ConservingGramMetric.letter (some k)
  | .half => (1/2 : LaurentSeries ℚ) • parent

def hardWord : List (Label ι) := (Finset.univ.toList : List ι).map Label.hard

theorem base_sum : (∑ a : Option ι, basePoint a) = CayleyGramFamily.mask Finset.univ := by
  simp only [Fintype.sum_option,basePoint,zero_add]
  exact CayleyGramFamily.sum_basis Finset.univ

theorem half_endpoint : (leaf Label.half : ι → ℚ) =
    (1/2 : ℚ) • endpointParent (basePoint : Option ι → (ι → ℚ)) := by
  rw [endpointParent,base_sum]
  simp only [leaf,CayleyGramFamily.half,smul_neg,neg_smul]

theorem metric_symmetric (i j : ι) (x y : Option ι → LaurentSeries ℚ) :
    metric i j x y = metric i j y x :=
  ConservingGramMetric.metric_symmetric _ _ _ _ (CayleyGramFamily.metric_symmetric i j) x y

theorem parent_null (i j : ι) : metric i j parent parent = 0 := by
  apply ConservingGramMetric.parent_null
  rw [base_sum]
  exact CayleyGramFamily.total_null i j

theorem base_null (i j : ι) (hij : i≠j) (a : Option ι) :
    metric i j (ConservingGramMetric.letter a) (ConservingGramMetric.letter a) = 0 := by
  apply ConservingGramMetric.letter_null _ _ _ _ (by simpa using hij)
  cases a with
  | none => simp [basePoint]
  | some k => exact CayleyGramFamily.basis_null i j k hij

theorem momentum_null (i j : ι) (hij : i≠j) (a : Label ι) :
    metric i j (momentum a) (momentum a) = 0 := by
  cases a with
  | soft => exact base_null i j hij none
  | hard k => exact base_null i j hij (some k)
  | half => simp [momentum,map_smul,LinearMap.smul_apply,parent_null]

theorem half_base_specializes (i j : ι) (a : Option ι) :
    CayleySoftRegular.Specializes (metric i j (momentum Label.half) (ConservingGramMetric.letter a))
      (CayleyGramFamily.metric i j (leaf Label.half) (basePoint a)) := by
  simp only [momentum,half_endpoint,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact specializes_mul half_specializes
    (ConservingParentPairing.parent_letter (CayleyGramFamily.metric i j) basePoint (some i) (some j) a)

theorem half_half_specializes (i j : ι) :
    CayleySoftRegular.Specializes (metric i j (momentum Label.half) (momentum Label.half))
      (CayleyGramFamily.metric i j (leaf Label.half) (leaf Label.half)) := by
  simp only [momentum,half_endpoint,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact specializes_mul half_specializes (specializes_mul half_specializes
    (ConservingParentPairing.parent_parent (CayleyGramFamily.metric i j) basePoint (some i) (some j)))

theorem pair_specializes (i j : ι) (a b : Label ι) :
    CayleySoftRegular.Specializes (metric i j (momentum a) (momentum b))
      (CayleyGramFamily.metric i j (leaf a) (leaf b)) := by
  cases a <;> cases b
  · exact ConservingGramMetric.pair_specializes _ _ _ _ none none
  · exact ConservingGramMetric.pair_specializes _ _ _ _ none (some _)
  · rw [metric_symmetric,CayleyGramFamily.metric_symmetric]
    exact half_base_specializes i j none
  · exact ConservingGramMetric.pair_specializes _ _ _ _ (some _) none
  · exact ConservingGramMetric.pair_specializes _ _ _ _ (some _) (some _)
  · rw [metric_symmetric,CayleyGramFamily.metric_symmetric]
    exact half_base_specializes i j (some _)
  · exact half_base_specializes i j none
  · exact half_base_specializes i j (some _)
  · exact half_half_specializes i j

theorem conservation : momentum Label.soft + ((hardWord : List (Label ι)).map momentum).sum + parent = 0 := by
  simp only [hardWord,List.map_map,Function.comp_def,momentum,full_sum,parent,
    ConservingGramMetric.parent,Fintype.sum_option]
  abel

theorem hard_norm_nonzero (i j : ι) (hL : 3 ≤ Fintype.card ι) :
    prop (metric i j) (((hardWord : List (Label ι)).map momentum)) ≠ 0 := by
  let S : Finset (Option ι) := Finset.univ.image some
  have hs : S.card = Fintype.card ι := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (Option.some_injective ι),Finset.card_univ]
  have hsum : ((hardWord : List (Label ι)).map momentum).sum =
      ∑ a ∈ S, ConservingGramMetric.letter a := by
    simp only [hardWord,List.map_map,Function.comp_def,momentum,full_sum,S]
    rw [Finset.sum_image]
    intro a ha b hb h
    exact Option.some.inj h
  rw [prop,total,hsum]
  apply ConservingGramMetric.sum_norm_ne_zero
  · omega
  · simp only [Fintype.card_option,hs]
    omega

theorem soft_parent_nonzero (i j : ι) (hij : i≠j) (hL : 3 ≤ Fintype.card ι) :
    metric i j (momentum Label.soft) parent ≠ 0 := by
  have : CharZero (LaurentSeries ℚ) :=
    (RingHom.charZero_iff (HahnSeries.C_injective (R := ℚ) (Γ := ℤ))).mp inferInstance
  have hn := hard_norm_nonzero i j hL
  rw [CayleySoftOverlap.overlap_prop (metric i j) (momentum Label.soft) parent
    (hardWord.map momentum) (metric_symmetric i j) (momentum_null i j hij Label.soft)
    (parent_null i j) conservation] at hn
  exact fun hz => hn (by rw [hz,mul_zero])

end
end YMEYM.CayleyConservingPath
