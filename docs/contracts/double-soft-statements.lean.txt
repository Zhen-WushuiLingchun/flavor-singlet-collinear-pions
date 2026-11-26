import YMEYM.CayleySplitSoft
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.RCLike.Basic

/- Frozen statement text for the adjacent double-soft expansion of the Cayley amplitude.
   Reviewed 2026-11-26 against FROZEN-SOFT-CONTRACT.md; read the two files together.

   Eleven propositions are frozen:
     A1Contract, A1ComponentsContract        the two soft operators
     A2Contract                              their vanishing on the collinear slice
     A3Contract, A3TaylorContract            the generic endpoint and the analytic recoil
     G1Contract                              first-order expansion, two exceptional root terms
     G2Contract                              the same expansion as -(S0 + S1) A_{n-2}
     ChainContract, AdvisorChainContract     the collinear specialisation of G2
     Ref13NormalizationContract, Ref13OperatorContract   conversion to the conventions of Ref13
   Each is to be proved by a theorem whose type is exactly the proposition, with no added binder.
   The definitions below, and the project definitions they call, are the statement definitions of
   the baseline.

   Names.  The complete word is (l, M..., r, a, b) with b the amputated root.  Lean's `r` is the
   hard neighbour of `a` (the paper's L); Lean's `l` is the hard neighbour of `b` (the paper's R).
   The soft legs are a = X * p and b = X * q; `X` is the paper's epsilon.

   Two things may be adapted to the layout of the main library without another review:
   the import lines, and the name of the enclosing namespace.  Any other change returns for review.

   No Lean process was invoked for this file. -/
set_option autoImplicit false
universe u v

namespace PionProjection.DoubleSoft
noncomputable section
open YMEYM
open scoped BigOperators

/-! ### A1. The two soft operators -/

/-- The soft denominator `d_j = k_j·(k_a+k_b) + k_a·k_b`. -/
def softDen {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (k a b : V) : F :=
  B k (a + b) + B a b

/-- The leading operator, Eq. `eq:double-soft-leading`.
`kL` is the hard neighbour of `a`, `kR` the hard neighbour of `b`. -/
def leading {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (kL kR a b : V) : F :=
  ((B kL (a - b) + B a b) / softDen B kL a b +
    (B kR (b - a) + B a b) / softDen B kR a b) / 2

/-- The weight of the exceptional root term next to `kL`: `k_L·k_b / d_L`. -/
def weightL {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (kL a b : V) : F :=
  B kL b / softDen B kL a b

/-- The weight of the exceptional root term next to `kR`: `k_R·k_a / d_R`. -/
def weightR {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (kR a b : V) : F :=
  B kR a / softDen B kR a b

/-- `a_μ b_ν J^{μν}` acts as the derivative in the slot of `k` along this direction. -/
def angularDir {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (k a b : V) : V :=
  B k a • b - B k b • a

def A1Contract : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (kL kR k a b : V),
    ((2 : F) ≠ 0 → softDen B kL a b ≠ 0 → softDen B kR a b ≠ 0 →
      leading B kL kR a b = 1 - weightL B kL a b - weightR B kR a b) ∧
    B k (angularDir B k a b) = 0 ∧
    angularDir B k b a = -angularDir B k a b

/-- Index form of `a_μ b_ν (k^μ ∂/∂k_ν - k^ν ∂/∂k_μ)` for an invertible metric:
`a_μ = (G a) μ`, and `∂/∂k_ν` is the derivative along `G⁻¹ e_ν`. -/
def A1ComponentsContract : Prop :=
  ∀ (K : Type u) [Field K] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (k a b : ι → K), IsUnit G.det →
    (∑ μ : ι, ∑ ν : ι, (Matrix.mulVec G a μ * Matrix.mulVec G b ν) •
        (k μ • Matrix.mulVec G⁻¹ (Pi.single ν 1) - k ν • Matrix.mulVec G⁻¹ (Pi.single μ 1))) =
      angularDir (Matrix.toBilin' G) k a b

/-! ### A2. The collinear slice, including the equal split -/

def A2Contract : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (kL kR k Q : V) (x y : F),
    (B Q Q = 0 → softDen B k (x • Q) (y • Q) = (x + y) * B k Q) ∧
    (B Q Q = 0 → x + y ≠ 0 → B kL Q ≠ 0 → B kR Q ≠ 0 →
      leading B kL kR (x • Q) (y • Q) = 0) ∧
    angularDir B k (x • Q) (y • Q) = 0

/-! ### The domain of the double-soft expansion -/

/-- Adjacent soft legs `a = X * p`, `b = X * q` on a recoiling on-shell hard path.
For `p = z • Q`, `q = (1 - z) • Q` it follows from `CayleySplitSoft.Physical G Q l M r`
(`ChainContract`). -/
structure AdjacentPhysical {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (p q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) : Prop where
  symm : ∀ i j, G i j = G j i
  two_le : 2 ≤ M.length
  even : M.length % 2 = 0
  cons : (CayleyCollinearInterpolation.hardWord l M r).sum +
      CayleyCollinearInterpolation.parent p + CayleyCollinearInterpolation.parent q = 0
  null : ∀ h ∈ CayleyCollinearInterpolation.hardWord l M r, ChiralSoftRegular.seriesMetric G h h = 0
  nullp : Matrix.toBilin' G p p = 0
  nullq : Matrix.toBilin' G q q = 0
  domain : CayleyCollinearDomain.PositionalDomain G (p + q) l M r

/-- The actual amputated Cayley amplitude; the second soft leg is the root. -/
def actual {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (p q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) :
    LaurentSeries K :=
  CayleyTrees.amplitude (ChiralSoftRegular.metric G)
    ((CayleyCollinearInterpolation.hardWord l M r ++
      [CayleyCollinearInterpolation.parent p, CayleyCollinearInterpolation.parent q]).map
        ChiralSoftRegular.lift)

/-! ### A3. The generic endpoint -/

/-- Endpoint momenta of the complete cyclic word: the hard legs, then the two soft legs. -/
def endpointWord {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) :
    List (ι → K) :=
  (CayleyCollinearInterpolation.hardWord l M r).map ChiralSoftRegular.atZero ++ [0, 0]

/-- Every planar odd channel of the complete word is nonzero at the endpoint, except the two
channels made of one hard neighbour and both soft legs; the two neighbours pair with `Q`.
The first excluded pair of blocks is `(r,a,b)`, `(a,b,l)`; the second is their complements. -/
def GenericEndpoint {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) : Prop :=
  (∀ s d : ℕ, d % 2 = 1 → 3 ≤ d → d + 3 ≤ (endpointWord l M r).length →
      s < (endpointWord l M r).length →
      ¬ (d = 3 ∧ (s + 3 = (endpointWord l M r).length ∨ s + 2 = (endpointWord l M r).length)) →
      ¬ (d + 3 = (endpointWord l M r).length ∧ (s = 0 ∨ s = 1)) →
      CayleyTrees.prop (Matrix.toBilin' G) (((endpointWord l M r).rotate s).take d) ≠ 0) ∧
  Matrix.toBilin' G (ChiralSoftRegular.atZero l) Q ≠ 0 ∧
  Matrix.toBilin' G (ChiralSoftRegular.atZero r) Q ≠ 0

def A3Contract : Prop :=
  ∀ (K : Type u) [Field K] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K),
    M.length % 2 = 0 →
    ((CayleyCollinearInterpolation.hardWord l M r).map ChiralSoftRegular.atZero).sum = 0 →
    (GenericEndpoint G Q l M r ↔ CayleyCollinearDomain.PositionalDomain G Q l M r)

/-- Taylor series at `0` of a scalar function. -/
def taylorSeries {𝕜 : Type*} [RCLike 𝕜] (f : 𝕜 → 𝕜) : PowerSeries 𝕜 :=
  PowerSeries.mk fun n => ((n.factorial : 𝕜))⁻¹ * iteratedDeriv n f 0

def taylorVec {𝕜 ι : Type*} [RCLike 𝕜] (k : 𝕜 → ι → 𝕜) : ι → PowerSeries 𝕜 :=
  fun i => taylorSeries fun ε => k ε i

/-- An analytic on-shell recoil with a generic endpoint gives the formal domain. -/
def A3TaylorContract : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι 𝕜) (p q : ι → 𝕜)
    (kl : 𝕜 → ι → 𝕜) (kM : List (𝕜 → ι → 𝕜)) (kr : 𝕜 → ι → 𝕜),
    (∀ k ∈ kl :: (kM ++ [kr]), ∀ i, AnalyticAt 𝕜 (fun ε => k ε i) 0) →
    (∀ᶠ ε in nhds (0 : 𝕜), ((kl :: (kM ++ [kr])).map fun k => k ε).sum + ε • (p + q) = 0) →
    (∀ k ∈ kl :: (kM ++ [kr]), ∀ᶠ ε in nhds (0 : 𝕜), Matrix.toBilin' G (k ε) (k ε) = 0) →
    (∀ i j, G i j = G j i) → 2 ≤ kM.length → kM.length % 2 = 0 →
    Matrix.toBilin' G p p = 0 → Matrix.toBilin' G q q = 0 →
    GenericEndpoint G (p + q) (taylorVec kl) (kM.map taylorVec) (taylorVec kr) →
    AdjacentPhysical G p q (taylorVec kl) (kM.map taylorVec) (taylorVec kr) ∧
      ∀ k ∈ kl :: (kM ++ [kr]), ChiralSoftRegular.atZero (taylorVec k) = k 0

/-! ### G1. Two exceptional root terms and the regular remainder -/

def G1Contract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (p q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K),
    AdjacentPhysical G p q l M r →
    let B := ChiralSoftRegular.metric G
    let a := ChiralSoftRegular.lift (CayleyCollinearInterpolation.parent p)
    let b := ChiralSoftRegular.lift (CayleyCollinearInterpolation.parent q)
    let kL := ChiralSoftRegular.lift r
    let kR := ChiralSoftRegular.lift l
    softDen B kL a b ≠ 0 ∧ softDen B kR a b ≠ 0 ∧
    ∃ E : PowerSeries K,
      actual G p q l M r =
        weightL B kL a b * CayleyTrees.numer B ((l :: M).map ChiralSoftRegular.lift) +
        weightR B kR a b * CayleyTrees.numer B ((M ++ [r]).map ChiralSoftRegular.lift) -
        CayleyTrees.numer B
          (((l + CayleyCollinearInterpolation.parent p) :: M).map ChiralSoftRegular.lift) +
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 2 * E)

/-! ### G2. The same expansion as `-(S0 + S1) A_{n-2}` -/

/-- The word with the leg at position `c` (counted cyclically) as amputated root. -/
def rootedHard {α : Type*} (c : ℕ) (w : List α) : List α :=
  (w.rotate (c + 1)).dropLast

/-- A constant momentum. -/
def constVec {K ι : Type*} [Field K] (k : ι → K) : ι → PowerSeries K :=
  fun i => PowerSeries.C (k i)

/-- The straight line `k + X * u`. -/
def lineVec {K ι : Type*} [Field K] (k u : ι → K) : ι → PowerSeries K :=
  fun i => PowerSeries.C (k i) + PowerSeries.X * PowerSeries.C (u i)

def G2Contract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (p q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) (c : ℕ),
    AdjacentPhysical G p q l M r →
    let B := ChiralSoftRegular.metric G
    let a := ChiralSoftRegular.lift (CayleyCollinearInterpolation.parent p)
    let b := ChiralSoftRegular.lift (CayleyCollinearInterpolation.parent q)
    let kL := ChiralSoftRegular.atZero r
    let kR := ChiralSoftRegular.atZero l
    let M₀ := M.map fun h => constVec (ChiralSoftRegular.atZero h)
    let uL := angularDir (Matrix.toBilin' G) kL p q
    let uR := angularDir (Matrix.toBilin' G) kR q p
    ∃ (A₀ δL δR : K) (E : PowerSeries K),
      CayleyTwoJet.Jet
        (CayleyTrees.numer B ((rootedHard c
          (CayleyCollinearInterpolation.hardWord (constVec kR) M₀ (lineVec kL uL))).map
            ChiralSoftRegular.lift)) A₀ δL ∧
      CayleyTwoJet.Jet
        (CayleyTrees.numer B ((rootedHard c
          (CayleyCollinearInterpolation.hardWord (lineVec kR uR) M₀ (constVec kL))).map
            ChiralSoftRegular.lift)) A₀ δR ∧
      actual G p q l M r +
          leading B (ChiralSoftRegular.lift r) (ChiralSoftRegular.lift l) a b *
            CayleyTrees.numer B ((rootedHard c
              (CayleyCollinearInterpolation.hardWord l M r)).map ChiralSoftRegular.lift) +
          ChiralSoftRegular.inclusion (PowerSeries.X * PowerSeries.C
            (δL / Matrix.toBilin' G kL (p + q) + δR / Matrix.toBilin' G kR (p + q))) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 2 * E)

/-! ### C. The collinear specialisation: the advisor's chain -/

/-- On the collinear slice the hypotheses of G2 hold, both operators vanish, and `actual`
is the amplitude of `CayleySplitSoft.split_amplitude`. -/
def ChainContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) (z : K),
    CayleySplitSoft.Physical G Q l M r →
    let p := z • Q
    let q := (1 - z) • Q
    AdjacentPhysical G p q l M r ∧
    leading (ChiralSoftRegular.metric G) (ChiralSoftRegular.lift r) (ChiralSoftRegular.lift l)
      (ChiralSoftRegular.lift (CayleyCollinearInterpolation.parent p))
      (ChiralSoftRegular.lift (CayleyCollinearInterpolation.parent q)) = 0 ∧
    angularDir (Matrix.toBilin' G) (ChiralSoftRegular.atZero r) p q = 0 ∧
    angularDir (Matrix.toBilin' G) (ChiralSoftRegular.atZero l) q p = 0 ∧
    actual G p q l M r =
      CayleyTrees.amplitude (ChiralSoftRegular.metric G)
        ((CayleyCollinearInterpolation.hardWord l M r ++
          [CayleyCollinearInterpolation.soft Q z,
            CayleyCollinearInterpolation.soft Q (1 - z)]).map ChiralSoftRegular.lift)

/-- The conclusion of `CayleySplitSoft.split_amplitude`, obtained from G2 and the vanishing of
the two operators. -/
def AdvisorChainContract : Prop :=
  G2Contract.{u, v} → ChainContract.{u, v} →
  ∀ (K : Type u) [Field K] [CharZero K] (ι : Type v) [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) (z : K),
    CayleySplitSoft.Physical G Q l M r →
    ∃ E : PowerSeries K,
      CayleyTrees.amplitude (ChiralSoftRegular.metric G)
        ((CayleyCollinearInterpolation.hardWord l M r ++
          [CayleyCollinearInterpolation.soft Q z,
            CayleyCollinearInterpolation.soft Q (1 - z)]).map ChiralSoftRegular.lift) =
        ChiralSoftRegular.inclusion (PowerSeries.X ^ 2 * E)

/-! ### R. Conversion to the conventions of Ref13 -/

/-- Vertex weight of Ref13, Eq. (A.5), with `c = 1/(2F^2)`. -/
def vertexF {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (c : K) (p : List (List V)) : K :=
  (-c) ^ ((p.length - 1) / 2) * B (CayleyTrees.oddSum p) (CayleyTrees.oddSum p)

/-- Berends–Giele current of Ref13, Eq. (A.6). -/
def currFuelF {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (c : K) : ℕ → List V → K
  | 0, _ => 0
  | n + 1, w =>
    if w.length = 1 then 1
    else -(((CayleyTrees.oddSplits w).map fun p =>
        vertexF B c p * (p.map (currFuelF B c n)).prod).sum) / CayleyTrees.prop B w

def numerF {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (c : K) (w : List V) : K :=
  ((CayleyTrees.oddSplits w).map fun p =>
    vertexF B c p * (p.map (currFuelF B c w.length)).prod).sum

def Ref13NormalizationContract : Prop :=
  ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (c : K) (w : List V),
    numerF B c w = c ^ ((w.length - 1) / 2) * CayleyTrees.numer B w

/-- The leading operator at soft scale `t`: the leading factor of Ref13, Eq. (1.6), the `p·q`
part of Eq. (1.7), and an explicit remainder of order `t^2`. -/
def Ref13OperatorContract : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (kL kR p q : V) (t : F),
    (2 : F) ≠ 0 → t ≠ 0 → B kL (p + q) ≠ 0 → B kR (p + q) ≠ 0 →
    B kL (p + q) + t * B p q ≠ 0 → B kR (p + q) + t * B p q ≠ 0 →
    leading B kL kR (t • p) (t • q) =
      (B kL (p - q) / B kL (p + q) + B kR (q - p) / B kR (p + q)) / 2 +
      t * B p q * (B kL q / B kL (p + q) ^ 2 + B kR p / B kR (p + q) ^ 2) -
      t ^ 2 * B p q ^ 2 *
        (B kL q / (B kL (p + q) ^ 2 * (B kL (p + q) + t * B p q)) +
          B kR p / (B kR (p + q) ^ 2 * (B kR (p + q) + t * B p q)))

end
end PionProjection.DoubleSoft
