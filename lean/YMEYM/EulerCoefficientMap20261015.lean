import YMEYM.ProperEulerOffShell20261015
import YMEYM.ActualArcOrderedBG20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyEulerCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CayleyTraceWordAdapter20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/two-chi-physical-euler-20261015/EulerCoefficientMap20261015.lean`.
Original SHA-256 `f489cbf82c6d42ba01f7ffb59369863df29b51cee5e55a69ac4542bf241a5318`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.EulerCoefficientMap20261015

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.TraceWordPDeriv20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.ActualArcOrderedBG20261015

noncomputable section

variable {A R F ι P : Type*} [CommRing A] [CommRing R]

theorem lowJet_map (f : A →+* R) (x : LowVar F ι) :
    MvPolynomial.map f (lowJet (R := A) x) = lowJet (R := R) x := by
  rcases x with a | (⟨a,mu⟩ | ⟨a,mu,nu⟩) <;> simp [lowJet,phi,v,w]

theorem embed_map (f : A →+* R) (L : Low (R := A) (A := F) (ι := ι)) :
    embed (MvPolynomial.map f L) = MvPolynomial.map f (embed L) := by
  induction L using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a x ha => simp only [map_mul,MvPolynomial.map_X,embed_X,ha,lowJet_map]

theorem total_map (f : A →+* R) (mu : ι) (L : Jet (R := A) (A := F) (ι := ι)) :
    total mu (MvPolynomial.map f L) = MvPolynomial.map f (total mu L) := by
  induction L using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a x ha =>
    rcases x with ⟨a',I⟩
    simp only [map_mul,MvPolynomial.map_X,total_mul,total_X,map_add,ha]

variable [Fintype F] [Fintype ι]

theorem lphi_map (f : A →+* R) (L : Low (R := A) (A := F) (ι := ι)) (a : F) :
    lphi (MvPolynomial.map f L) a=MvPolynomial.map f (lphi L a) := by
  simp only [lphi,MvPolynomial.pderiv_map,embed_map]

theorem p_map (f : A →+* R) (L : Low (R := A) (A := F) (ι := ι)) (a : F) (mu : ι) :
    p (MvPolynomial.map f L) a mu=MvPolynomial.map f (p L a mu) := by
  simp only [p,MvPolynomial.pderiv_map,embed_map]

theorem q_map (f : A →+* R) (half : A) (L : Low (R := A) (A := F) (ι := ι)) (a : F) (mu nu : ι) :
    q (f half) (MvPolynomial.map f L) a mu nu=MvPolynomial.map f (q half L a mu nu) := by
  simp only [q,rawQ,MvPolynomial.pderiv_map,embed_map,map_mul,map_add,MvPolynomial.map_C]

theorem momentum_map (f : A →+* R) (half : A) (L : Low (R := A) (A := F) (ι := ι)) (a : F) (mu : ι) :
    momentum (f half) (MvPolynomial.map f L) a mu=MvPolynomial.map f (momentum half L a mu) := by
  simp only [momentum,p_map,q_map,total_map,map_sub,map_sum]

theorem euler_map (f : A →+* R) (half : A) (L : Low (R := A) (A := F) (ι := ι)) (a : F) :
    euler (f half) (MvPolynomial.map f L) a = MvPolynomial.map f (euler half L a) := by
  simp only [euler,lphi_map,momentum_map,total_map,map_sub,map_sum]

variable [Fintype P]

def mapModes (f : A →+* R) (x : F → MvPolynomial P A) : F → MvPolynomial P R :=
  fun a => MvPolynomial.map f (x a)

theorem momentumWeight_map (f : A →+* R) (omega : P → A) (d : P →₀ ℕ) :
    momentumWeight (fun i => f (omega i)) d = f (momentumWeight omega d) := by
  simp only [momentumWeight,map_sum,map_mul,map_natCast]

theorem multiplier_map (f : A →+* R) (omega : ι → P → A) (I : ι →₀ ℕ) (d : P →₀ ℕ) :
    jetMultiplier (fun mu i => f (omega mu i)) I d = f (jetMultiplier omega I d) := by
  simp only [jetMultiplier,Finsupp.prod,map_prod,map_pow,momentumWeight_map]

theorem modeJetValue_map (f : A →+* R) (omega : ι → P → A)
    (x : F → MvPolynomial P A) (j : JetVar F ι) :
    modeJetValue (fun mu i => f (omega mu i)) (mapModes f x) j =
      MvPolynomial.map f (modeJetValue omega x j) := by
  rcases j with ⟨a,I⟩
  apply MvPolynomial.ext
  intro d
  simp only [coefficient_modeJetValue,mapModes,MvPolynomial.coeff_map,multiplier_map,map_mul]

theorem modeEvaluation_map (f : A →+* R) (omega : ι → P → A)
    (x : F → MvPolynomial P A) (L : Jet (R := A) (A := F) (ι := ι)) :
    modeEvaluation (fun mu i => f (omega mu i)) (mapModes f x) (MvPolynomial.map f L) =
      MvPolynomial.map f (modeEvaluation omega x L) := by
  induction L using MvPolynomial.induction_on with
  | C a => simp [modeEvaluation]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a j ha =>
    have hx : modeEvaluation (fun mu i => f (omega mu i)) (mapModes f x) (X j) =
        MvPolynomial.map f (modeEvaluation omega x (X j)) := by
      simpa only [modeEvaluation,eval₂Hom_X'] using modeJetValue_map f omega x j
    simp only [map_mul,MvPolynomial.map_X,ha,hx]

theorem actualEulerCoefficient_map (f : A →+* R) (half : A)
    (L : Low (R := A) (A := F) (ι := ι)) (omega : ι → P → A)
    (x : F → MvPolynomial P A) (a : F) (d : P →₀ ℕ) :
    actualEulerCoefficient (f half) (MvPolynomial.map f L)
      (fun mu i => f (omega mu i)) (mapModes f x) a d =
        f (actualEulerCoefficient half L omega x a d) := by
  unfold actualEulerCoefficient
  rw [euler_map,modeEvaluation_map,MvPolynomial.coeff_map]

section ActualAction

variable {c : Type*} [Fintype c]

theorem lowProduct_map (f : A →+* R) (ss : List (Slot ι)) (a b : c) :
    MvPolynomial.map f (lowProduct (R := A) ss a b) = lowProduct (R := R) ss a b := by
  induction ss generalizing a b with
  | nil => by_cases hab : a=b <;> simp [lowProduct,Matrix.one_apply,hab]
  | cons s ss ih =>
    simp only [lowProduct,Matrix.mul_apply,map_sum,map_mul,lowMatrix,Matrix.of_apply,MvPolynomial.map_X]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]

theorem finiteTraceDensity_map (f : A →+* R) (terms : List (A × List (Slot ι))) :
    MvPolynomial.map f (finiteTraceDensity (c := c) terms) =
      finiteTraceDensity (c := c) (mapWords f terms) := by
  unfold finiteTraceDensity mapWords
  rw [map_list_sum]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  simp only [traceDensity,map_mul,MvPolynomial.map_C]
  congr 1
  simp only [Matrix.trace,Matrix.diag_apply,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => lowProduct_map f term.2 _ _)

theorem interactionWords_map (f : A →+* R) (g : ι → ι → A)
    (ii half third coupling : A) (cutoff : ℕ) :
    mapWords f (interactionTraceWords g ii half third coupling cutoff) =
      interactionTraceWords (fun mu nu => f (g mu nu)) (f ii) (f half) (f third) (f coupling) cutoff := by
  simp only [interactionTraceWords,mapWords_append,mapWords_scale,mapWords_flatMap,
    map_kineticTraceWords,map_l6TraceWords]

theorem finiteInteraction_map_color {n : ℕ} (f : A →+* R) (g : ι → ι → A)
    (ii half third coupling : A) (cutoff : ℕ) :
    MvPolynomial.map f (finiteCayleyInteraction (c := Fin n) g ii half third coupling cutoff) =
      finiteCayleyInteraction (c := Fin n) (fun mu nu => f (g mu nu))
        (f ii) (f half) (f third) (f coupling) cutoff := by
  rw [actual_Cayley_interaction_trace_words,actual_Cayley_interaction_trace_words,
    finiteTraceDensity_map,interactionWords_map]

theorem finiteAction_map {n : ℕ} (f : A →+* R) (g : ι → ι → A)
    (ii half third coupling : A) (cutoff : ℕ) (hcutoff : 2≤cutoff) :
    MvPolynomial.map f (finiteCayleyAction (c := Fin n) g ii half third coupling cutoff) =
      finiteCayleyAction (c := Fin n) (fun mu nu => f (g mu nu))
        (f ii) (f half) (f third) (f coupling) cutoff := by
  rw [actual_finite_Cayley_decomposition _ _ _ _ _ _ hcutoff,
    actual_finite_Cayley_decomposition _ _ _ _ _ _ hcutoff,map_add,finiteInteraction_map_color]
  congr 1
  simp only [pairedKineticLagrangian,map_mul,map_sum,MvPolynomial.map_C,MvPolynomial.map_X]

end ActualAction

end

end YMEYM.EulerCoefficientMap20261015

