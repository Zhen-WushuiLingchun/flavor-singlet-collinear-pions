import YMEYM.ConservingGramMetric

/-! Pair specialization extends from the constructive conserved Gram basis to
its actual parent momentum and a half-parent external leg. -/
set_option autoImplicit false
namespace YMEYM.ConservingParentPairing
noncomputable section
open CayleySoftRegular ChiralSoftRegular CayleyPairingSpecialization
open scoped BigOperators
variable {K α V : Type*} [Field K] [CharZero K] [Fintype α] [DecidableEq α]
variable [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V) (p : α → V) (u v : α)

theorem full_sum {A : Type*} [AddCommMonoid A] (f : α → A) :
    ((Finset.univ.toList : List α).map f).sum = ∑ i, f i := by
  simpa using (List.sum_toFinset f (Finset.nodup_toList (Finset.univ : Finset α))).symm

def endpointParent : V := -(∑ i, p i)

theorem parent_letter (i : α) :
    Specializes
      (ConservingGramMetric.metric B p u v ConservingGramMetric.parent (ConservingGramMetric.letter i))
      (B (endpointParent p) (p i)) := by
  have h := pairing_sum_specializes B (ConservingGramMetric.metric B p u v)
    p ConservingGramMetric.letter (ConservingGramMetric.pair_specializes B p u v)
    Finset.univ.toList [i]
  simp only [List.map_singleton,List.sum_singleton,full_sum] at h
  simpa only [ConservingGramMetric.parent,endpointParent,map_neg,LinearMap.neg_apply]
    using specializes_neg h

theorem parent_parent :
    Specializes
      (ConservingGramMetric.metric B p u v ConservingGramMetric.parent ConservingGramMetric.parent)
      (B (endpointParent p) (endpointParent p)) := by
  have h := pairing_sum_specializes B (ConservingGramMetric.metric B p u v)
    p ConservingGramMetric.letter (ConservingGramMetric.pair_specializes B p u v)
    Finset.univ.toList Finset.univ.toList
  simp only [full_sum] at h
  simpa only [ConservingGramMetric.parent,endpointParent,map_neg,LinearMap.neg_apply,neg_neg] using h

theorem half_specializes : Specializes (1/2 : LaurentSeries K) (1/2 : K) := by
  have : CharZero (LaurentSeries K) :=
    (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance
  simpa only [one_add_one_eq_two,one_div] using specializes_inv
    (specializes_add (specializes_one (K:=K)) (specializes_one (K:=K))) (by norm_num)

end
end YMEYM.ConservingParentPairing
