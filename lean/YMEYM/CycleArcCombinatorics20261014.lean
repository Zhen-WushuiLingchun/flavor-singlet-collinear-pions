import YMEYM.CycleChargePolynomial20261014

/-! Incidence on a single directed cycle detects an actual030 pathDegree.
The continuous arc is a finite sum of consecutive, separately labelled edges;
it is not defined by the incidence equation or by current support. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open Fin.NatCast
namespace YMEYM.CycleArcCombinatorics20261014
noncomputable section
open YMEYM.CycleChargePolynomial20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerCurrentStep20261014
variable {h : ℕ} [NeZero h]

theorem degree_finite (d : Fin h →₀ ℕ) : degree d=∑ v : Fin h, d v :=
  Finsupp.sum_fintype d (fun _ m => m) (fun _ => rfl)

theorem rotate_invariant_constant (f : Fin h → ℤ) (hf : ∀ v, f (finRotate h v)=f v)
    (a b : Fin h) : f b=f a := by
  have hi (m : ℕ) : f ((finRotate h : Fin h → Fin h)^[m] a)=f a := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',hf,ih]
  have hk := hi (b-a).val
  rw [← finCycle_eq_finRotate_iterate,finCycle_apply] at hk
  have he : a+(b-a)=b := by abel
  rw [he] at hk
  exact hk

theorem equal_incidence_constant (d e : Fin h →₀ ℕ) (he : incidence d=incidence e)
    (a b : Fin h) : (d b : ℤ)-(e b : ℤ)=(d a : ℤ)-(e a : ℤ) := by
  apply rotate_invariant_constant (fun v => (d v : ℤ)-(e v : ℤ)) _ a b
  intro v
  have hv := congrFun he (finRotate h v)
  simp only [incidence,Equiv.symm_apply_apply] at hv
  omega

theorem pathDegree_charge (a : Fin h) (m : ℕ) : incidence (pathDegree a m)=endpoint a (advance a m) := by
  induction m generalizing a with
  | zero => simp [pathDegree_zero,advance_zero]
  | succ m ih =>
    rw [pathDegree_succ,incidence_add,incidence_single,ih]
    have hn : finRotate h a=advance a 1 := by simp [advance,finRotate_apply]
    rw [hn,endpoint_telescope,← advance_add,Nat.add_comm 1 m]

theorem advance_injective_below (a : Fin h) {k l : ℕ} (hk : k<h) (hl : l<h)
    (he : advance a k=advance a l) : k=l := by
  change a+(k : Fin h)=a+(l : Fin h) at he
  have hc : (k : Fin h)=(l : Fin h) := add_left_cancel he
  have hv := congrArg Fin.val hc
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl] using hv

theorem pathDegree_first_one (a : Fin h) (m : ℕ) (hm : 0 < m) (hbound : m < h) : pathDegree a m a=1 := by
  unfold pathDegree
  rw [Finsupp.finsetSum_apply]
  let k0 : Fin m := ⟨0,hm⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0,advance_zero]
  · intro k _ hk
    have hne : advance a k.val≠a := by
      intro he
      have hz : k.val=0 := advance_injective_below a (lt_trans k.isLt hbound) (by omega)
        (by simpa only [advance_zero] using he)
      apply hk
      exact Fin.ext hz
    simp [Finsupp.single_apply,hne]
  · simp

theorem pathDegree_end_zero (a : Fin h) (m : ℕ) (hbound : m < h) : pathDegree a m (advance a m)=0 := by
  unfold pathDegree
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hne : advance a k.val≠advance a m := by
    intro he
    have hk := advance_injective_below a (lt_trans k.isLt hbound) hbound he
    omega
  simp [Finsupp.single_apply,hne]

theorem pathDegree_degree (a : Fin h) (m : ℕ) : degree (pathDegree a m)=m := by
  rw [degree_finite,pathDegree_total]

theorem proper_positive_endpoint_ne (d : Fin h →₀ ℕ) (a b : Fin h)
    (hpos : 0<degree d) (hproper : degree d<h) (hcharge : incidence d=endpoint a b) : a≠b := by
  intro hab
  subst b
  have hz : incidence d=incidence (0 : Fin h →₀ ℕ) := by simpa only [endpoint_self,incidence_zero] using hcharge
  have hc (v : Fin h) : d v=d a := by
    have hv := equal_incidence_constant d 0 hz a v
    simpa using hv
  have hk : 0<d a := by
    by_contra hn
    have hk0 : d a=0 := by omega
    have hd0 : d=0 := by ext v; rw [hc v,hk0]; rfl
    rw [hd0,degree_zero] at hpos
    omega
  have hdeg : degree d=h*d a := by
    rw [degree_finite]
    simp only [hc]
    simp
  nlinarith

/-- Exact explicit continuous arc, with its length equal to the number of
position labels; empty and the whole cycle are excluded by stated bounds. -/
theorem squarefree_proper_charge_is_arc (d : Fin h →₀ ℕ) (a b : Fin h)
    (hpos : 0<degree d) (hproper : degree d<h) (hsq : SquarefreePosition d)
    (hcharge : incidence d=endpoint a b) :
    a≠b ∧ d=pathDegree a (degree d) ∧ b=advance a (degree d) := by
  have hab := proper_positive_endpoint_ne d a b hpos hproper hcharge
  let m := (b-a).val
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hz =>
    (sub_ne_zero.mpr (Ne.symm hab)) (Fin.ext (by simpa [m] using hz)))
  have hbound : m < h := (b-a).isLt
  have hend : advance a m=b := by simp [advance,m]
  have hp : incidence (pathDegree a m)=endpoint a b := by rw [pathDegree_charge,hend]
  have hda : d a=1 := by
    have hv := congrFun hcharge a
    simp only [incidence,endpoint,if_pos rfl,if_neg hab,sub_zero] at hv
    change (d a : ℤ)-(d ((finRotate h).symm a) : ℤ)=1 at hv
    have ha : d a≤1 := hsq a
    have hpre : d ((finRotate h).symm a)≤1 := hsq ((finRotate h).symm a)
    omega
  have hdpath : d=pathDegree a m := by
    ext v
    have hv := equal_incidence_constant d (pathDegree a m) (hcharge.trans hp.symm) a v
    rw [hda,pathDegree_first_one a m hm hbound] at hv
    omega
  have hdegree : degree d=m := by rw [hdpath,pathDegree_degree]
  exact ⟨hab,by rw [hdegree]; exact hdpath,by rw [hdegree]; exact hend.symm⟩

theorem endpoint_injective (a b c d : Fin h) (hab : a≠b) (he : endpoint a b=endpoint c d) : a=c ∧ b=d := by
  have hac : a=c := by
    by_contra hne
    have hv := congrFun he a
    simp only [endpoint,if_pos rfl,if_neg hab,sub_zero,if_neg hne] at hv
    split_ifs at hv <;> omega
  have hbd : b=d := by
    by_contra hne
    have hv := congrFun he b
    simp only [endpoint,if_neg (Ne.symm hab),if_pos rfl,zero_sub,if_neg hne] at hv
    split_ifs at hv <;> omega
  exact ⟨hac,hbd⟩

def ProperCyclicArc (d : Fin h →₀ ℕ) : Prop :=
  ∃ a : Fin h, 0<degree d ∧ degree d<h ∧ d=pathDegree a (degree d)

end
end YMEYM.CycleArcCombinatorics20261014
