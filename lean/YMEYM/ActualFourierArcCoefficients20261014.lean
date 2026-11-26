import YMEYM.CurrentPositionDictionary20261014
import YMEYM.ActualKineticEuler20261014
import YMEYM.ArcPositionPolynomial20261014
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyCyclicArcSupport20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.JetFourierEvaluation20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.SquarefreeTraceCongruence20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ActualFourierArcCoefficients20261014.lean`.
Original SHA-256 `8bd1746272864bf1cd0ff5b2292e22850e65b10f6458fce466f981f89cdd7a7c`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.ActualCurrentTraceBridge20261014

open MvPolynomial
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.CayleyCyclicArcSupport20261014
open YMEYM.CycleArcCombinatorics20261014
open YMEYM.JetFourierEvaluation20261014

noncomputable section

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ} [NeZero h]

@[simp] theorem pushDegree_zero : pushDegree (0 : Fin h →₀ ℕ)=0 := by ext z; simp

@[simp] theorem pullDegree_zero : pullDegree (0 : ZMod h →₀ ℕ)=0 := by ext i; simp

theorem degree_pull (d : ZMod h →₀ ℕ) : degree (pullDegree d)=∑ z : ZMod h, d z := by
  rw [degree_finite]
  simp only [pullDegree_apply]
  exact (cycleEquiv h).sum_comp d

theorem proper_pull (d : ZMod h →₀ ℕ)
    (hle : d ≤ YMEYM.CyclicCurrentTraceAssembly20261014.topDegree h)
    (hz : d≠0) (ht : d≠YMEYM.CyclicCurrentTraceAssembly20261014.topDegree h) :
    0<degree (pullDegree d) ∧ degree (pullDegree d)<h ∧ SquarefreePosition (pullDegree d) := by
  have hsq : SquarefreePosition (pullDegree d) := by
    intro i
    simpa only [pullDegree_apply,YMEYM.CyclicCurrentTraceAssembly20261014.topDegree_apply]
      using Finsupp.le_def.mp hle (cycleEquiv h i)
  have hn : pullDegree d≠0 := by
    intro he
    apply hz
    rw [← push_pull d,he,pushDegree_zero]
  have hpos : 0<degree (pullDegree d) := Nat.pos_of_ne_zero (fun he => hn ((degree_eq_zero _).mp he))
  have hnf : pullDegree d≠allDegree h := by
    intro he
    apply ht
    rw [← push_pull d,he,push_top]
  have hzero : ∃ i : Fin h, pullDegree d i=0 := by
    by_contra he
    push Not at he
    apply hnf
    ext i
    have hi := hsq i
    have hnz := he i
    simp only [allDegree_apply]
    omega
  obtain ⟨i,hi⟩ := hzero
  have hlt : (∑ j : Fin h, pullDegree d j)<∑ j : Fin h, (1 : ℕ) :=
    Finset.sum_lt_sum (fun j _ => hsq j) ⟨i,Finset.mem_univ i,by rw [hi]; decide⟩
  exact ⟨hpos,by simpa [degree_finite] using hlt,hsq⟩

theorem arcSlot_coefficient (c : YMEYM.CyclicCurrentTraceAssembly20261014.SlotCoeff R h)
    (s t : ZMod h) (d : ZMod h →₀ ℕ)
    (hpos : 0<∑ z : ZMod h,d z) (hbound : (∑ z : ZMod h,d z)<h) :
    (YMEYM.CyclicCurrentTraceAssembly20261014.arcSlot c s t).coeff d =
      if d=YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s (∑ z : ZMod h,d z) ∧
          t=s+(↑(∑ z : ZMod h,d z) : ZMod h) then c s (∑ z : ZMod h,d z) else 0 := by
  let N := ∑ z : ZMod h,d z
  change (YMEYM.CyclicCurrentTraceAssembly20261014.arcSlot c s t).coeff d =
    if d=YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s N ∧ t=s+(N : ZMod h)
      then c s N else 0
  let n0 : YMEYM.CyclicCurrentTraceAssembly20261014.ProperLen h := ⟨⟨N,hbound⟩,hpos⟩
  unfold YMEYM.CyclicCurrentTraceAssembly20261014.arcSlot
  simp only [Matrix.sum_apply,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single n0]
    · change (Matrix.single s (s+(N : ZMod h)) (monomial
        (YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s N) (c s N)) s t).coeff d =
        if d=YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s N ∧ t=s+(N : ZMod h)
          then c s N else 0
      by_cases hp : d=YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s N
      <;> by_cases ht : t=s+(N : ZMod h)
      <;> simp [Matrix.single_apply,MvPolynomial.coeff_monomial,hp,ht,eq_comm]
    · intro n _ hn
      have hd : YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s n.val.val≠d := by
        intro he
        have hsum := congrArg (fun e : ZMod h →₀ ℕ => ∑ z : ZMod h,e z) he
        rw [YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree_total] at hsum
        exact hn (Subtype.ext (Fin.ext hsum))
      by_cases ht : t=s+(n.val.val : ZMod h)
      <;> simp [Matrix.single_apply,MvPolynomial.coeff_monomial,ht,hd,eq_comm]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro n _
    simp [Matrix.single_apply,hi,eq_comm]
  · simp

variable (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d))

def actualFourierMatrix (I : ι →₀ ℕ) : Matrix (Fin h) (Fin h) (MvPolynomial (Fin h) R) :=
  Matrix.of fun i j => multiFourier omega I (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (i,j))

def actualSlotCoeff (I : ι →₀ ℕ) : YMEYM.CyclicCurrentTraceAssembly20261014.SlotCoeff R h :=
  fun s ell => let i := (cycleEquiv h).symm s
    jetMultiplier omega I (pathDegree i ell) *
      (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (i,advance i ell)).coeff (pathDegree i ell)

theorem actual_current_zero_coefficient (i j : Fin h) :
    (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (i,j)).coeff 0=0 :=
  properCurrent_zeroConstant Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff)
    g omega hreg cyclicWave (i,j)

theorem actual_fourier_zero_constant (I : ι →₀ ℕ) :
    YMEYM.CyclicCurrentTraceAssembly20261014.ZeroConstant
      (cycleMatrix (actualFourierMatrix g ii half third coupling cutoff omega hreg I)) := by
  intro s t
  rw [cycleMatrix,Matrix.of_apply,cycleRename_pull_coefficient,pullDegree_zero]
  simp only [actualFourierMatrix,Matrix.of_apply,coefficient_multiFourier,
    actual_current_zero_coefficient,mul_zero]

theorem actual_fourier_proper_coefficients (hhalf : 2*half=1) (I : ι →₀ ℕ) :
    YMEYM.CyclicCurrentTraceAssembly20261014.ProperSquarefreeCoefficients
      (cycleMatrix (actualFourierMatrix g ii half third coupling cutoff omega hreg I))
      (YMEYM.CyclicCurrentTraceAssembly20261014.arcSlot (actualSlotCoeff g ii half third coupling cutoff omega hreg I)) := by
  intro s t d hle hz ht
  obtain ⟨hpos,hbound,hsq⟩ := proper_pull d hle hz ht
  rw [cycleMatrix,Matrix.of_apply,cycleRename_pull_coefficient]
  simp only [actualFourierMatrix,Matrix.of_apply,coefficient_multiFourier]
  rw [arcSlot_coefficient _ s t d (by simpa [degree_pull] using hpos) (by simpa [degree_pull] using hbound)]
  rw [← degree_pull]
  let i := (cycleEquiv h).symm s
  let j := (cycleEquiv h).symm t
  let n := degree (pullDegree d)
  change jetMultiplier omega I (pullDegree d) *
    (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (i,j)).coeff (pullDegree d) =
    if d=YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s n ∧ t=s+(n : ZMod h)
      then actualSlotCoeff g ii half third coupling cutoff omega hreg I s n else 0
  by_cases ha : d=YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s n ∧ t=s+(n : ZMod h)
  · have hp : pullDegree d=pathDegree i n := by
      have hpush : d=pushDegree (pathDegree i n) := by
        simpa only [push_path,i,Equiv.apply_symm_apply] using ha.1
      simpa only [pull_push] using congrArg pullDegree hpush
    have hj : j=advance i n := by
      apply (cycleEquiv h).injective
      simpa only [i,j,Equiv.apply_symm_apply,cycle_advance] using ha.2
    rw [if_pos ha]
    change jetMultiplier omega I (pullDegree d) *
      (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (i,j)).coeff (pullDegree d) =
      jetMultiplier omega I (pathDegree i n) *
      (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (i,advance i n)).coeff (pathDegree i n)
    rw [hp,hj]
  · have hzero : (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave (i,j)).coeff (pullDegree d)=0 := by
      by_contra hn
      obtain ⟨_,hp,hj⟩ := actual_Cayley_nonzero_proper_coefficient_arc g ii half third coupling
        hhalf cutoff omega hreg i j (pullDegree d) hpos hbound hsq hn
      change pullDegree d=pathDegree i n at hp
      change j=advance i n at hj
      apply ha
      constructor
      · calc
          d=pushDegree (pullDegree d) := (push_pull d).symm
          _=pushDegree (pathDegree i n) := congrArg pushDegree hp
          _=YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree s n := by
            simpa only [i,Equiv.apply_symm_apply] using push_path i n
      · have he := congrArg (cycleEquiv h) hj
        simpa only [i,j,Equiv.apply_symm_apply,cycle_advance] using he
    rw [if_neg ha,hzero,mul_zero]

end

end YMEYM.ActualCurrentTraceBridge20261014

