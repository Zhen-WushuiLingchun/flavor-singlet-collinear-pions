import YMEYM.CayleyKineticQuadratic20261014
import YMEYM.ProperEulerSquarefreeBridge20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.CayleyContractedDensity20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.CayleyDensityHomogeneous20261014
import YMEYM.CayleyLowOrders20261014
import YMEYM.JetFactorDegree20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.TwoClosedInvariantHilbert20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CayleyFiniteEulerWard20261014.lean`.
Original SHA-256 `5581e1d2f12be285d3bb933d0d2f69e230885321e92b1ec93eee651cec7543ad`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.CayleyFiniteEulerWard20261014

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.TwoClosedInvariantHilbert20261014
open YMEYM.CayleyContractedDensity20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.JetFactorDegree20261014
open YMEYM.CayleyDensityHomogeneous20261014
open YMEYM.CayleyLowOrders20261014
open YMEYM.CayleyKineticQuadratic20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.ProperEulerSquarefreeBridge20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.JetFourierNoether20261014

noncomputable section

variable {R c ι : Type*} [CommRing R] [Fintype c] [Fintype ι]

local notation "L" => Low (R := R) (A := c×c) (ι := ι)

def kineticTaylor (g : ι → ι → R) (ii half : R) (d : ℕ) : L :=
  generatedLagrangian g (kineticExpression ii half d)

def l6Taylor (g : ι → ι → R) (ii third : R) (d : ℕ) : L :=
  generatedLagrangian g (l6Expression ii third d)

def finiteCayleyAction (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ) : L :=
  (∑ d∈Finset.range (cutoff+1), kineticTaylor g ii half d) +
    C coupling*(∑ d∈Finset.range (cutoff+1), l6Taylor g ii third d)

def finiteCayleyInteraction (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ) : L :=
  (∑ d∈(Finset.range (cutoff+1)).filter (fun d => 3≤d), kineticTaylor g ii half d) +
    C coupling*(∑ d∈(Finset.range (cutoff+1)).filter (fun d => 4≤d), l6Taylor g ii third d)

theorem actual_finite_Cayley_decomposition (g : ι → ι → R) (ii half third coupling : R)
    (cutoff : ℕ) (hcutoff : 2≤cutoff) :
    finiteCayleyAction g ii half third coupling cutoff=
      pairedKineticLagrangian (F := c×c) half g Prod.swap+
        finiteCayleyInteraction g ii half third coupling cutoff := by
  have hk (d : ℕ) : kineticTaylor (c := c) g ii half d=
      (if d=2 then kineticTaylor g ii half 2 else 0)+
      (if 3≤d then kineticTaylor g ii half d else 0) := by
    by_cases h2 : d=2
    · subst d
      simp
    · by_cases h3 : 3≤d
      · simp [h2,h3]
      · rw [show kineticTaylor g ii half d=0 from actual_kinetic_below_two g ii half d (by omega)]
        simp [h2,h3]
  have hl (d : ℕ) : l6Taylor (c := c) g ii third d=if 4≤d then l6Taylor g ii third d else 0 := by
    by_cases h4 : 4≤d
    · simp [h4]
    · rw [show l6Taylor g ii third d=0 from actual_l6_below_four g ii third d (by omega)]
      simp [h4]
  unfold finiteCayleyAction finiteCayleyInteraction
  have hks : (∑ d∈Finset.range (cutoff+1), kineticTaylor (c := c) g ii half d)=
      kineticTaylor g ii half 2+
        ∑ d∈(Finset.range (cutoff+1)).filter (fun d => 3≤d), kineticTaylor g ii half d := by
    calc
      _ = ∑ d∈Finset.range (cutoff+1), ((if d=2 then kineticTaylor g ii half 2 else 0)+
          (if 3≤d then kineticTaylor g ii half d else 0)) := Finset.sum_congr rfl (fun d _ => hk d)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        have hs2 : (∑ d∈Finset.range (cutoff+1), if d=2 then kineticTaylor (c := c) g ii half 2 else 0)=
            kineticTaylor g ii half 2 := by simp [show 2<cutoff+1 by omega]
        rw [hs2,Finset.sum_filter]
  have hls : (∑ d∈Finset.range (cutoff+1), l6Taylor (c := c) g ii third d)=
      ∑ d∈(Finset.range (cutoff+1)).filter (fun d => 4≤d), l6Taylor g ii third d := by
    calc
      _ = ∑ d∈Finset.range (cutoff+1), if 4≤d then l6Taylor g ii third d else 0 :=
        Finset.sum_congr rfl (fun d _ => hl d)
      _ = _ := (Finset.sum_filter _ _).symm
  rw [hks,hls]
  have hquad : kineticTaylor (c := c) g ii half 2=pairedKineticLagrangian half g Prod.swap :=
    actual_kinetic_Taylor_two g ii half
  rw [hquad,add_assoc]

theorem actual_finite_Cayley_interaction_atLeast (g : ι → ι → R)
    (ii half third coupling : R) (cutoff : ℕ) :
    AtLeast 3 (finiteCayleyInteraction (c := c) g ii half third coupling cutoff) := by
  apply atLeast_add
  · apply atLeast_sum
    intro d hd
    exact homogeneous_atLeast (actual_kinetic_Taylor_homogeneous g ii half d)
      (Finset.mem_filter.mp hd).2
  · apply atLeast_scale
    apply atLeast_sum
    intro d hd
    exact homogeneous_atLeast (actual_l6_Taylor_homogeneous g ii third d)
      (by have := (Finset.mem_filter.mp hd).2; omega)

theorem actual_finite_Cayley_Euler_support (g : ι → ι → R)
    (ii half third coupling : R) (cutoff : ℕ) (a : c×c)
    (e : JetVar (c×c) ι →₀ ℕ)
    (he : e∈(euler half (finiteCayleyInteraction g ii half third coupling cutoff) a).support) :
    2≤degree e :=
  (atLeast_iff_support 2 _).mp
    (actual_Euler_atLeast half (actual_finite_Cayley_interaction_atLeast g ii half third coupling cutoff) a) e he

theorem actual_finite_Cayley_literal_density (g : ι → ι → R)
    (ii half third coupling : R) (hii : ii*ii= -1) (hhalf : 2*half=1) (cutoff : ℕ) :
    embed (finiteCayleyAction (c := c) g ii half third coupling cutoff)=
      (∑ d∈Finset.range (cutoff+1), PowerSeries.coeff d (literalKinetic ii half g)) +
        C coupling*(∑ d∈Finset.range (cutoff+1), PowerSeries.coeff d (literalL6 ii half third g)) := by
  simp only [finiteCayleyAction,kineticTaylor,l6Taylor,map_add,map_mul,map_sum,embed_C,
    actual_kinetic_density_evaluation g ii half hii hhalf,
    actual_l6_density_evaluation g ii half third hii hhalf]

variable {P : Type*} [Fintype P]

def actualCayleyCurrent (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (omega : ι → P → R) (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))
    (wave : P → (c×c) → R) : (c×c) → MvPolynomial P R :=
  properCurrent Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff) g omega hreg wave

theorem transpose_involutive : Function.Involutive (Prod.swap : c×c → c×c) := by
  rintro ⟨a,b⟩
  rfl

end

end YMEYM.CayleyFiniteEulerWard20261014

