import YMEYM.HiddenZerosFrozen
import YMEYM.DiskPeriodBG
import YMEYM.PionProjection

set_option autoImplicit false
universe u v
namespace PionProjection
noncomputable section
open YMEYM
open scoped BigOperators

/-! ## Part II.  S7: the seven-point vertex of Appendix B -/
namespace SevenVertex

-- eq:seven-ambiguity-vertex.
def dV7 {K : Type*} [Field K] (s : Fin 6 → Fin 6 → K) (t : Fin 6 → K) : K :=
  ∑ i : Fin 6, t i * t (i+1) * s (i+2) (i+3) * s (i+4) (i+5)

def mdot (u v : Fin 4 → ℚ) : ℚ := -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def kW : Fin 6 → Fin 4 → ℚ :=
  ![![-4, 0, 0, 4], ![-4, 0, 0, -4], ![2, 2, 0, 0], ![2, 0, 2, 0], ![2, -2, 0, 0], ![2, 0, -2, 0]]

def PW : Fin 4 → ℚ := ![5, 3, 4, 0]

def SevenVertexContract : Prop :=
  -- Adler zero of pion l: the vertex is linear in the momentum of pion l.
  (∀ (K : Type u) [Field K] [CharZero K] (s : Fin 6 → Fin 6 → K) (t : Fin 6 → K) (l : Fin 6)
      (ε : K),
      dV7 (fun a b => if a = l ∨ b = l then ε * s a b else s a b)
          (fun a => if a = l then ε * t a else t a) = ε * dV7 s t) ∧
  -- Singlet: homogeneous of degree two in the singlet momentum.
  (∀ (K : Type u) [Field K] [CharZero K] (s : Fin 6 → Fin 6 → K) (t : Fin 6 → K) (ε : K),
      dV7 s (fun a => ε * t a) = ε ^ 2 * dV7 s t) ∧
  -- A legal four-dimensional point at which the coefficient of ε^2 is nonzero.
  ((∀ a, mdot (kW a) (kW a) = 0) ∧ (∑ a, kW a = 0) ∧ mdot PW PW = 0 ∧
    dV7 (fun a b => 2 * mdot (kW a) (kW b)) (fun a => 2 * mdot (kW a) PW) = 966656)

end SevenVertex

/-! ## Part III.  SF: the linear contact polynomial of Appendix A.1 -/
namespace LinearContact

def Massless {K : Type*} [Field K] (n : ℕ) (s : Fin n → Fin n → K) : Prop :=
  (∀ a b, s a b = s b a) ∧ (∀ a, s a a = 0) ∧ ∀ a, ∑ b, s a b = 0

def LinearContactContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ) (c : Fin n → Fin n → K),
    4 ≤ n → (∀ a b, c a b = c b a) →
    -- the polynomial vanishes on every configuration with four surviving legs
    (∀ (s : Fin n → Fin n → K) (Q : Finset (Fin n)), Q.card = 4 → Massless n s →
        (∀ a b, (a ∉ Q ∨ b ∉ Q) → s a b = 0) → ∑ a, ∑ b, c a b * s a b = 0) →
    (∃ u : Fin n → K, ∀ a b, a ≠ b → c a b = u a + u b) ∧
    ∀ s : Fin n → Fin n → K, Massless n s → ∑ a, ∑ b, c a b * s a b = 0

end LinearContact

/-! ## Part IV.  PF: the Pfaffian phase of Appendix A.1 -/
namespace PfaffianPhase

-- Pfaffian of the submatrix on an index list, expanded along the first row.
def pfFuel {R : Type*} [CommRing R] (M : ℕ → ℕ → R) : ℕ → List ℕ → R
  | _, [] => 1
  | 0, _ :: _ => 0
  | f + 1, a :: rest =>
      ((List.range rest.length).map fun j =>
        (-1 : R) ^ j * M a (rest.getD j 0) * pfFuel M f (rest.eraseIdx j)).sum

def pf {R : Type*} [CommRing R] (M : ℕ → ℕ → R) (L : List ℕ) : R := pfFuel M L.length L

-- eq:dr-pfaffian-phase.  Labels 1, …, n; `kk a b` is k_a·k_b; the trace legs are i < j.
def PfaffianPhaseContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ) (z : ℕ → K) (kk : ℕ → ℕ → K) (i j : ℕ),
    4 ≤ n → n % 2 = 0 → 1 ≤ i → i < j → j ≤ n →
    (∀ a b, kk a b = kk b a) → (∀ a b, 1 ≤ a → a < b → b ≤ n → z a ≠ z b) →
    let A : ℕ → ℕ → K := fun a b => if a = b then 0 else kk a b / (z a - z b)
    let Bm : ℕ → ℕ → K := fun a b =>
      if a = b then 0
      else if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 / (z a - z b)
      else if a = i ∨ a = j ∨ b = i ∨ b = j then 0
      else -(A a b)
    -- Ψ with C = 0: rows 1, …, n carry A and rows n+1, …, 2n carry B
    let Psi : ℕ → ℕ → K := fun a b =>
      if a ≤ n ∧ b ≤ n then A a b
      else if n < a ∧ n < b then Bm (a - n) (b - n)
      else 0
    let all : List ℕ := (List.range n).map (· + 1)
    let rest : List ℕ := all.filter fun a => a ≠ i ∧ a ≠ j
    let both : List ℕ := ((List.range (2 * n)).map (· + 1)).filter fun a => a ≠ i ∧ a ≠ j
    let pfA' : K := (-1 : K) ^ (i + j) / (z i - z j) * pf A rest
    pf Bm all = (-1 : K) ^ (i + j + 1) * (-1 : K) ^ ((n - 2) / 2) * pf A rest / (z i - z j) ∧
    pf Psi both = pf A rest * pf Bm all ∧
    (-1 : K) ^ (i + j) / (z i - z j) * pf Psi both = (-1 : K) ^ (n / 2) * pfA' ^ 2

end PfaffianPhase

/-! ## Part V.  KL: the residue block of Appendix A.3 -/
namespace KLTResidue

abbrev Tab := MvPolynomial (ℕ × ℕ) ℚ
abbrev TabF := FractionRing Tab

def genTable : ℕ → ℕ → TabF := fun i j => algebraMap Tab TabF (MvPolynomial.X (i, j))

def tabEval {K : Type*} [Field K] [CharZero K] (s : ℕ → ℕ → K) : Tab →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) fun e => s e.1 e.2

-- Every channel of the word other than `skip` is nonzero.
def bgRegular {K : Type*} [Field K] (s : ℕ → ℕ → K) (A skip : List ℕ) : Prop :=
  ∀ W : List ℕ, W <:+: A → 2 ≤ W.length → W.length < A.length → W ≠ skip →
    DiskPeriodBG.sA s W ≠ 0

-- eq:klt-product-residue, first half, with ε_I = +1 in the orders below.
-- I = (a, ρ, d), J = (γ, b, c) with c the omitted last label, and x is the internal leg
-- on the J side: s_{x v} = Σ_{u ∈ I} s_{u v}.
-- Rows B = (a, ρ, d, γ, b, c), columns C = (a, τ, d, δ, c, b).
def ResidueContract : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (s : ℕ → ℕ → K) (a d b x : ℕ) (ρ τ γ δ : List ℕ),
    let I : List ℕ := a :: ρ ++ [d]
    let A : List ℕ := I ++ γ ++ [b]
    A.Nodup → x ∉ A → τ.Perm ρ → δ.Perm γ →
    DiskPeriodBG.sA s I = 0 →
    (∀ v ∈ γ ++ [b], DiskPeriodBG.sp s x v = (I.map fun u => DiskPeriodBG.sp s u v).sum) →
    bgRegular s A I →
    RegularAt (tabEval s)
      (DiskPeriodBG.sA genTable I *
        (DiskPeriodBG.numer genTable A (b :: a :: τ ++ [d] ++ δ)).1)
      ((DiskPeriodBG.numer s I (a :: τ ++ [d])).1 *
        (DiskPeriodBG.numer s (x :: γ ++ [b]) (b :: x :: δ)).1)

-- Generic on-shell table of m points, labels 1, …, m-1 kept.
def shellTable (m : ℕ) : ℕ → ℕ → FractionRing (HiddenZeros.ShellRing (m-1)) := fun i j =>
  if h : (1 ≤ i ∧ i ≤ m-1) ∧ (1 ≤ j ∧ j ≤ m-1) then
    algebraMap (HiddenZeros.ShellRing (m-1)) (FractionRing (HiddenZeros.ShellRing (m-1)))
      (HiddenZeros.shellS (m-1) ⟨i-1, by omega⟩ ⟨j-1, by omega⟩)
  else 0

-- eq:klt-product-residue, second half: the two lower blocks are invertible, so
-- rank R = (i-2)!(j-2)!.
def LowerRankContract : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    let cols := DiskKernelRows.columns m
    (Matrix.of fun (p q : Fin cols.length) =>
        (DiskPeriodBG.numer (shellTable m) (1 :: cols.get p ++ [m-1])
          (1 :: cols.get q ++ [m-1])).1).det ≠ 0 ∧
    (Matrix.of fun (p q : Fin cols.length) =>
        DiskPeriodBG.Z0 m (shellTable m) (cols.get p) (cols.get q)).det ≠ 0

end KLTResidue

end
end PionProjection
