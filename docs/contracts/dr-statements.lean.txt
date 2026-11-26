import YMEYM.DRFrame
import YMEYM.TensorGenerators275
import YMEYM.DiskSource
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Algebra

/- Frozen statement text for the all-multiplicity pion projection.
   Reviewed 2026-11-26 against FROZEN-CONTRACT.md; read the two files together.

   Three propositions are frozen: RegularContract (a), EndpointContract (b), GenericChannelsContract (c).
   Each is to be proved by a theorem whose type is exactly the proposition, with no added binder.
   The definitions below, and the project definitions they call, are the statement definitions of
   the baseline.

   Two things may be adapted to the layout of the main library without another review:
   the import lines, and the name of the enclosing namespace.  Any other change returns for review.

   No Lean process was invoked for this file. -/
set_option autoImplicit false
universe u v

namespace PionProjection
noncomputable section
open YMEYM
open scoped BigOperators

/-! ### (a) The complete tree on the common regular domain -/

def projectedTree {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (i j : ℕ) (W : List ℕ) : K :=
  TensorGenerators275.ymAmp (DRFrame.drMetric G)
    (fun r => DRFrame.phys (k r))
    (fun r => if r = i ∨ r = j then DRFrame.anchor else DRFrame.copy (k r)) W

def commonRegular {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]
    (g : σ → K) (k : ℕ → σ → K) (W : List ℕ) : Prop :=
  ∀ r : ℕ, ∀ I : List ℕ, I <:+: W.rotate r → 2 ≤ I.length → I.length+2 ≤ W.length →
    CayleyTrees.prop (Matrix.toBilin' (Matrix.diagonal g)) (I.map k) ≠ 0

def RegularContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (σ : Type v) [Fintype σ] [DecidableEq σ]
    (g : σ → K) (k : ℕ → σ → K) (i j : ℕ) (W : List ℕ),
    4 ≤ W.length → W.Nodup → i ∈ W → j ∈ W → i ≠ j → W.length % 2 = 0 →
    (∀ r ∈ W, Matrix.toBilin' (Matrix.diagonal g) (k r) (k r) = 0) →
    TensorGenerators275.mom k W = 0 → commonRegular g k W →
    projectedTree (Matrix.diagonal g) k i j W =
      (-1 : K)^(W.length / 2) *
        CayleyTrees.amplitude (Matrix.toBilin' (Matrix.diagonal g)) (W.map k)

/-! ### The generic kinematics -/

-- 0-based polynomial coordinates on edges within the first n-1 legs, omitting (0,1).
abbrev Axis (n : ℕ) := Fin (n-1)
abbrev Edge (n : ℕ) :=
  {t : Axis n × Axis n // t.1 < t.2 ∧ ¬ (t.1.val = 0 ∧ t.2.val = 1)}
abbrev Base (n : ℕ) := MvPolynomial (Edge n) ℚ
abbrev Func (n : ℕ) := FractionRing (Base n)

-- s_12 is minus the sum of the independent edges, since the final momentum is null.
def smallS (n : ℕ) (r s : Axis n) : Base n :=
  if (r.val = 0 ∧ s.val = 1) ∨ (s.val = 0 ∧ r.val = 1)
  then -(∑ e : Edge n, MvPolynomial.X e)
  else ∑ e : Edge n, if e.val = (r,s) ∨ e.val = (s,r) then MvPolynomial.X e else 0

def gram (n : ℕ) : Matrix (Axis n) (Axis n) (Func n) :=
  fun r s => algebraMap (Base n) (Func n) (smallS n r s) / 2

-- Actual 1-based external labels. The n-th momentum is minus the sum of the basis.
def q (n : ℕ) (label : ℕ) (d : Axis n) : Func n :=
  if label = n then -1 else if label = d.val+1 then 1 else 0

def rawYM (n i j : ℕ) (W : List ℕ) : Func n :=
  projectedTree (gram n) (q n) i j W

def genericPions (n : ℕ) (W : List ℕ) : Func n :=
  CayleyTrees.amplitude (Matrix.toBilin' (gram n)) (W.map (q n))

/-! ### (c) Every channel of the generic kinematics is invertible -/

def GenericChannelsContract : Prop :=
  ∀ (n : ℕ) (I : List ℕ), 4 ≤ n → I.Nodup → (∀ r ∈ I, 1 ≤ r ∧ r ≤ n) →
    2 ≤ I.length → I.length + 2 ≤ n →
    CayleyTrees.prop (Matrix.toBilin' (gram n)) (I.map (q n)) ≠ 0

/-! ### (b) The regular value at the equal-split endpoint -/

def RegularAt {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K]
    (ev : R →+* K) (z : FractionRing R) (value : K) : Prop :=
  ∃ A D : R, ev D ≠ 0 ∧ algebraMap R (FractionRing R) D * z = algebraMap R (FractionRing R) A ∧
    ev D * value = ev A

def endpointEval {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (n : ℕ) (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) : Base n →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun e =>
    2 * B (DiskSource.endpointLegN K k P n (e.val.1.val+1))
          (DiskSource.endpointLegN K k P n (e.val.2.val+1)))

def EndpointContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (n : ℕ) (rho : List ℕ) (i j : ℕ) (k : ℕ → V) (P : V),
    4 ≤ n → n % 2 = 0 → rho ∈ DiskKernelRows.columns n →
    1 ≤ i → i ≤ n-2 → 1 ≤ j → j ≤ n-2 → i ≠ j →
    (∀ a b, B a b = B b a) →
    (∀ r, 1 ≤ r → r ≤ n-2 → B (k r) (k r) = 0) → B P P = 0 →
    (∑ r ∈ Finset.Icc 1 (n-2), k r) + P = 0 →
    DiskSource.RegularWord B (DiskSource.diskWord K k P rho).dropLast →
    let W := [1] ++ rho ++ [n-1,n]
    let ev := endpointEval n B k P
    let C := DiskSource.Cvec B k P n rho
    RegularAt ev (rawYM n i j W) ((-1 : K)^(n/2) * C) ∧ RegularAt ev (genericPions n W) C

end
end PionProjection
