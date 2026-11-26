import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Off-shell Noether identity in the actual free differential polynomial ring

Jet variables are `(A,I)` with `I : Coord →₀ ℕ`. A total derivative is the
actual MvPolynomial derivation sending `X (A,I)` to `X (A,I+e_mu)`.
Low-jet Lagrangians are arbitrary polynomials in field, first, and ordered
second variables. Their evaluation identifies the two ordered second jets.
No Ward, chain-rule, mixed-derivative, or field-equation identity is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators
open MvPolynomial

namespace YMEYM.TwoClosedSecondJetNoether20261014
noncomputable section

variable {R A ι : Type*} [CommRing R]

abbrev JetVar (A ι : Type*) := A × (ι →₀ ℕ)
abbrev Jet := MvPolynomial (JetVar A ι) R
abbrev LowVar (A ι : Type*) := A ⊕ ((A × ι) ⊕ (A × ι × ι))
abbrev Low := MvPolynomial (LowVar A ι) R

def total (mu : ι) : Derivation R (Jet (R := R) (A := A) (ι := ι))
    (Jet (R := R) (A := A) (ι := ι)) :=
  MvPolynomial.mkDerivation R (fun x => X (x.1, x.2 + Finsupp.single mu 1))

@[simp] theorem total_X (mu : ι) (a : A) (I : ι →₀ ℕ) :
    total mu (X (a,I) : Jet (R := R)) = X (a,I + Finsupp.single mu 1) := by
  simp [total]

theorem total_mul (mu : ι) (f g : Jet (R := R) (A := A) (ι := ι)) :
    total mu (f*g) = total mu f * g + f * total mu g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring1

theorem total_commute (mu nu : ι) (f : Jet (R := R) (A := A) (ι := ι)) :
    total mu (total nu f) = total nu (total mu f) := by
  classical
  have hX (x : JetVar A ι) :
      total mu (total nu (X x : Jet (R := R))) =
        total nu (total mu (X x : Jet (R := R))) := by
    rcases x with ⟨a,I⟩
    simp only [total_X]
    congr 2
    ac_rfl
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f x hf =>
      simp only [total_mul, map_add, hf, hX]
      ring1

def phi (a : A) : Jet (R := R) (A := A) (ι := ι) := X (a,0)
def v (a : A) (mu : ι) : Jet (R := R) (A := A) (ι := ι) := X (a,Finsupp.single mu 1)
def w (a : A) (mu nu : ι) : Jet (R := R) (A := A) (ι := ι) :=
  X (a,Finsupp.single mu 1 + Finsupp.single nu 1)

@[simp] theorem total_phi (a : A) (mu : ι) : total mu (phi (R := R) a) = v a mu := by
  simp [phi,v]

@[simp] theorem total_v (a : A) (mu nu : ι) : total mu (v (R := R) a nu) = w a mu nu := by
  simp [v,w,add_comm]

theorem w_symmetric (a : A) (mu nu : ι) : w (R := R) a mu nu = w a nu mu := by
  simp [w,add_comm]

theorem total_w_reorder (a : A) (mu rho nu : ι) :
    total mu (w (R := R) a rho nu) = total nu (w a mu rho) := by
  simp only [w,total_X]
  congr 2
  ac_rfl

def lowJet (x : LowVar A ι) : Jet (R := R) (A := A) (ι := ι) :=
  match x with
  | .inl a => phi a
  | .inr (.inl (a,mu)) => v a mu
  | .inr (.inr (a,mu,nu)) => w a mu nu

def embed : Low (R := R) (A := A) (ι := ι) →ₐ[R] Jet (R := R) (A := A) (ι := ι) := aeval lowJet

@[simp] theorem embed_X (x : LowVar A ι) : embed (R := R) (X x) = lowJet x := by
  simp [embed]

@[simp] theorem embed_C (c : R) : embed (A := A) (ι := ι) (C c) = C c := by
  simp [embed]

variable [Fintype A] [Fintype ι]

/-- The actual polynomial chain rule; proved by C/add/mul-X induction. -/
theorem chain_rule (L : Low (R := R) (A := A) (ι := ι)) (nu : ι) :
    total nu (embed L) =
      ∑ x : LowVar A ι, embed (pderiv x L) * total nu (lowJet x) := by
  classical
  induction L using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
      simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f x hf =>
      simp only [map_mul,total_mul,hf,embed_X,pderiv_mul,map_add,add_mul]
      simp only [Finset.sum_add_distrib]
      have first : (∑ y : LowVar A ι,
          embed (pderiv y f) * lowJet x * total nu (lowJet y)) =
          (∑ y : LowVar A ι, embed (pderiv y f) * total nu (lowJet y)) * lowJet x := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        ring1
      have second : (∑ y : LowVar A ι,
          embed f * embed (pderiv y (X x)) * total nu (lowJet y)) =
            embed f * total nu (lowJet x) := by
        simp [pderiv_X,Pi.single_apply]
      rw [first,second]

def lphi (L : Low (R := R) (A := A) (ι := ι)) (a : A) : Jet (R := R) (A := A) (ι := ι) :=
  embed (pderiv (.inl a) L)

def p (L : Low (R := R) (A := A) (ι := ι)) (a : A) (mu : ι) : Jet (R := R) (A := A) (ι := ι) :=
  embed (pderiv (.inr (.inl (a,mu))) L)

def rawQ (L : Low (R := R) (A := A) (ι := ι)) (a : A) (mu rho : ι) :
    Jet (R := R) (A := A) (ι := ι) := embed (pderiv (.inr (.inr (a,mu,rho))) L)

/-- The 1/2 normalization is an explicit coefficient, with 2*half=1 below. -/
def q (half : R) (L : Low (R := R) (A := A) (ι := ι)) (a : A) (mu rho : ι) :
    Jet (R := R) (A := A) (ι := ι) :=
  C half * (rawQ L a mu rho + rawQ L a rho mu)

omit [Fintype A] [Fintype ι] in
theorem q_symmetric (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (a : A) (mu rho : ι) : q half L a mu rho = q half L a rho mu := by
  simp [q,add_comm]

omit [Fintype A] [Fintype ι] in
theorem half_double (half : R) (hhalf : 2*half=1)
    (f : Jet (R := R) (A := A) (ι := ι)) : C half * (f+f)=f := by
  have hh : (C half : Jet (R := R) (A := A) (ι := ι))*2=1 := by
    rw [← map_ofNat C 2, ← map_mul, mul_comm, hhalf, map_one]
  calc
    C half*(f+f) = (C half*2)*f := by ring1
    _ = f := by rw [hh,one_mul]

omit [Fintype A] in
theorem symmetrized_contraction (half : R) (hhalf : 2*half=1)
    (F H : ι → ι → Jet (R := R) (A := A) (ι := ι))
    (hH : ∀ mu rho, H mu rho=H rho mu) :
    (∑ mu, ∑ rho, (C half*(F mu rho+F rho mu))*H mu rho) =
      ∑ mu, ∑ rho, F mu rho*H mu rho := by
  have swap : (∑ mu, ∑ rho, F rho mu*H mu rho) = ∑ mu, ∑ rho, F mu rho*H mu rho := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro mu _
    apply Finset.sum_congr rfl
    intro rho _
    rw [hH rho mu]
  calc
    (∑ mu, ∑ rho, (C half*(F mu rho+F rho mu))*H mu rho) =
        C half*((∑ mu, ∑ rho, F mu rho*H mu rho) +
          (∑ mu, ∑ rho, F rho mu*H mu rho)) := by
      simp only [mul_add,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]
    _ = ∑ mu, ∑ rho, F mu rho*H mu rho := by rw [swap,half_double half hhalf]

theorem actual_second_jet_chain_rule (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι)) (nu : ι) :
    total nu (embed L) =
      (∑ a, lphi L a*v a nu) + (∑ a, ∑ mu, p L a mu*w a mu nu) +
        (∑ a, ∑ mu, ∑ rho, q half L a mu rho*total nu (w a mu rho)) := by
  rw [chain_rule]
  have qsum (a : A) : (∑ mu, ∑ rho, q half L a mu rho*total nu (w a mu rho)) =
      ∑ mu, ∑ rho, rawQ L a mu rho*total nu (w a mu rho) := by
    apply symmetrized_contraction half hhalf
    intro mu rho
    rw [w_symmetric a mu rho]
  simp only [qsum]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,lowJet,total_phi,total_v,lphi,p,rawQ]
  simp only [w_symmetric _ nu]
  abel

def momentum (half : R) (L : Low (R := R) (A := A) (ι := ι)) (a : A) (mu : ι) :
    Jet (R := R) (A := A) (ι := ι) := p L a mu - ∑ rho, total rho (q half L a mu rho)

def euler (half : R) (L : Low (R := R) (A := A) (ι := ι)) (a : A) :
    Jet (R := R) (A := A) (ι := ι) := lphi L a - ∑ mu, total mu (momentum half L a mu)

def flow (half : R) (L : Low (R := R) (A := A) (ι := ι)) (a : A) (mu nu : ι) :
    Jet (R := R) (A := A) (ι := ι) :=
  momentum half L a mu*v a nu + ∑ rho, q half L a mu rho*w a rho nu

omit [Fintype A] in
theorem q_divergence_reorder (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (a : A) (nu : ι) :
    (∑ mu, ∑ rho, total mu (q half L a mu rho)*w a rho nu) =
      ∑ mu, (∑ rho, total rho (q half L a mu rho))*w a mu nu := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mu _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro rho _
  rw [q_symmetric half L a rho mu]

omit [Fintype A] in
theorem flow_divergence (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (a : A) (nu : ι) :
    (∑ mu, total mu (flow half L a mu nu)) =
      (∑ mu, total mu (momentum half L a mu))*v a nu +
        (∑ mu, p L a mu*w a mu nu) +
          (∑ mu, ∑ rho, q half L a mu rho*total nu (w a mu rho)) := by
  simp only [flow,map_add,map_sum,total_mul,total_v,
    total_w_reorder,Finset.sum_add_distrib]
  rw [q_divergence_reorder]
  rw [← Finset.sum_mul]
  have hp : (∑ mu, momentum half L a mu*w a mu nu) +
      (∑ mu, (∑ rho, total rho (q half L a mu rho))*w a mu nu) =
        ∑ mu, p L a mu*w a mu nu := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro mu _
    simp only [momentum]
    ring1
  calc
    _ = (∑ mu, total mu (momentum half L a mu))*v a nu +
        ((∑ mu, momentum half L a mu*w a mu nu) +
        (∑ mu, (∑ rho, total rho (q half L a mu rho))*w a mu nu)) +
          (∑ mu, ∑ rho, q half L a mu rho*total nu (w a mu rho)) := by abel
    _ = _ := by rw [hp]

/-- The canonical tensor with one unraised translation index. -/
def canonicalMixed (half : R) (L : Low (R := R) (A := A) (ι := ι)) (mu nu : ι) :
    Jet (R := R) (A := A) (ι := ι) := by
  classical
  exact (∑ a, flow half L a mu nu) - if mu=nu then embed L else 0

/-- Off-shell identity from an arbitrary actual second-jet Lagrangian. -/
theorem actual_canonical_noether (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι)) (nu : ι) :
    (∑ mu, total mu (canonicalMixed half L mu nu)) =
      -(∑ a, euler half L a*v a nu) := by
  classical
  have diag : (∑ mu, total mu (if mu=nu then embed L else 0)) = total nu (embed L) := by
    simp [apply_ite]
  simp only [canonicalMixed,map_sub,map_sum,Finset.sum_sub_distrib]
  rw [diag,Finset.sum_comm]
  simp only [flow_divergence]
  rw [actual_second_jet_chain_rule half hhalf L nu]
  simp only [Finset.sum_add_distrib]
  simp only [euler,sub_mul,Finset.sum_sub_distrib]
  ring1

def raisedV (g : ι → ι → R) (a : A) (nu : ι) : Jet (R := R) (A := A) (ι := ι) :=
  ∑ sigma, C (g nu sigma)*v a sigma

def raisedW (g : ι → ι → R) (a : A) (rho nu : ι) : Jet (R := R) (A := A) (ι := ι) :=
  ∑ sigma, C (g nu sigma)*w a rho sigma

/-- Raise the second translation index with a fixed constant matrix. -/
def canonicalRaised (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (g : ι → ι → R) (mu nu : ι) : Jet (R := R) (A := A) (ι := ι) :=
  ∑ sigma, C (g nu sigma)*canonicalMixed half L mu sigma

/-- Literal SJ-stress canonical expression for a symmetric inverse metric. -/
theorem canonicalRaised_literal (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (g : ι → ι → R) (hg : ∀ mu nu, g mu nu=g nu mu) (mu nu : ι) :
    canonicalRaised half L g mu nu =
      (∑ a, (momentum half L a mu*raisedV g a nu +
        ∑ rho, q half L a mu rho*raisedW g a rho nu)) - C (g mu nu)*embed L := by
  classical
  unfold canonicalRaised canonicalMixed
  simp only [mul_sub,Finset.sum_sub_distrib]
  have diag : (∑ sigma, C (g nu sigma)*(if mu=sigma then embed L else 0)) =
      C (g mu nu)*embed L := by simp [hg]
  rw [diag]
  refine congrArg (fun f : Jet (R := R) (A := A) (ι := ι) => f-C (g mu nu)*embed L) ?_
  simp only [flow,raisedV,raisedW,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine congrArg₂ (fun f h : Jet (R := R) (A := A) (ι := ι) => f+h) ?_ ?_
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro sigma _
    ring1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro rho _
    apply Finset.sum_congr rfl
    intro sigma _
    ring1

theorem canonicalRaised_noether (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι)) (g : ι → ι → R) (nu : ι) :
    (∑ mu, total mu (canonicalRaised half L g mu nu)) =
      -(∑ a, euler half L a*raisedV g a nu) := by
  simp only [canonicalRaised,map_sum,total_mul,derivation_C,zero_mul,zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,actual_canonical_noether half hhalf]
  simp only [mul_neg,Finset.sum_neg_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [raisedV,Finset.mul_sum]
  refine congrArg (fun f : Jet (R := R) (A := A) (ι := ι) => -f) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro sigma _
  ring1

/-- The literal antisymmetric improvement from SJ-stress. -/
def improvement (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (g : ι → ι → R) (rho mu nu : ι) : Jet (R := R) (A := A) (ι := ι) :=
  ∑ a, (q half L a mu nu*raisedV g a rho - q half L a rho nu*raisedV g a mu)

theorem improvement_antisymmetric (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (g : ι → ι → R) (rho mu nu : ι) :
    improvement half L g rho mu nu = -improvement half L g mu rho nu := by
  simp only [improvement,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring1

/-- Double divergence is proved using actual commuting jet derivations. -/
theorem improvement_double_divergence (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι)) (g : ι → ι → R) (nu : ι) :
    (∑ mu, ∑ rho, total mu (total rho (improvement half L g rho mu nu))) = 0 := by
  let s := ∑ mu, ∑ rho, total mu (total rho (improvement half L g rho mu nu))
  have heq (mu rho : ι) : total rho (total mu (improvement half L g mu rho nu)) =
      -(total mu (total rho (improvement half L g rho mu nu))) := by
    conv_lhs =>
      rw [improvement_antisymmetric half L g mu rho nu]
      simp only [map_neg]
      rw [total_commute rho mu]
  have hn : s = -s := by
    dsimp [s]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro mu _
    apply Finset.sum_congr rfl
    intro rho _
    exact heq mu rho
  have hs : s+s=0 := by
    calc
      s+s = -s+s := congrArg (fun x => x+s) hn
      _ = 0 := neg_add_cancel s
  change s=0
  calc
    s = C half*(s+s) := (half_double half hhalf s).symm
    _ = 0 := by rw [hs,mul_zero]

def stress (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (g : ι → ι → R) (mu nu : ι) : Jet (R := R) (A := A) (ι := ι) :=
  canonicalRaised half L g mu nu + ∑ rho, total rho (improvement half L g rho mu nu)

/-- Full actual-polynomial SJ-Noether identity. No field equation is imposed. -/
theorem actual_second_jet_noether (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι)) (g : ι → ι → R) (nu : ι) :
    (∑ mu, total mu (stress half L g mu nu)) =
      -(∑ a, euler half L a*raisedV g a nu) := by
  simp only [stress,map_add,map_sum,Finset.sum_add_distrib]
  rw [canonicalRaised_noether half hhalf L g nu,
    improvement_double_divergence half hhalf L g nu,add_zero]

/-- Literal version of the proved tensor; it need not be symmetric for a
general L. Lorentz invariance and the Hilbert identification remain adapters. -/
theorem stress_literal (half : R) (L : Low (R := R) (A := A) (ι := ι))
    (g : ι → ι → R) (hg : ∀ mu nu, g mu nu=g nu mu) (mu nu : ι) :
    stress half L g mu nu =
      (∑ a, (momentum half L a mu*raisedV g a nu +
        ∑ rho, q half L a mu rho*raisedW g a rho nu)) - C (g mu nu)*embed L +
      ∑ rho, total rho (∑ a, (q half L a mu nu*raisedV g a rho -
        q half L a rho nu*raisedV g a mu)) := by
  rw [stress,canonicalRaised_literal half L g hg]
  rfl

/-- Fully expanded SJ-stress left-hand side, with the proved divergence. -/
theorem actual_second_jet_noether_literal (half : R) (hhalf : 2*half=1)
    (L : Low (R := R) (A := A) (ι := ι))
    (g : ι → ι → R) (hg : ∀ mu nu, g mu nu=g nu mu) (nu : ι) :
    (∑ mu, total mu (
      (∑ a, (momentum half L a mu*raisedV g a nu +
        ∑ rho, q half L a mu rho*raisedW g a rho nu)) - C (g mu nu)*embed L +
      ∑ rho, total rho (∑ a, (q half L a mu nu*raisedV g a rho -
        q half L a rho nu*raisedV g a mu)))) =
      -(∑ a, euler half L a*raisedV g a nu) := by
  simpa only [stress_literal half L g hg] using actual_second_jet_noether half hhalf L g nu

/-! A non-vacuous exact off-shell control: L = (phi'')^2/2 in one coordinate.
Its Euler polynomial is phi'''' and the Noether divergence is nonzero. -/

def scalarJet (n : ℕ) : Jet (R := ℚ) (A := Unit) (ι := Unit) :=
  X ((),Finsupp.single () n)

def quadraticSecondLagrangian : Low (R := ℚ) (A := Unit) (ι := Unit) :=
  C (1/2 : ℚ)*(X (.inr (.inr ((),(),())))^2)

@[simp] theorem total_scalarJet (n : ℕ) : total () (scalarJet n) = scalarJet (n+1) := by
  simp [scalarJet,← Finsupp.single_add]

theorem quadratic_control_p : p quadraticSecondLagrangian () ()=0 := by
  simp [p,quadraticSecondLagrangian]

theorem quadratic_control_lphi : lphi quadraticSecondLagrangian ()=0 := by
  simp [lphi,quadraticSecondLagrangian]

theorem quadratic_control_q : q (1/2) quadraticSecondLagrangian () () ()=scalarJet 2 := by
  simp [q,rawQ,quadraticSecondLagrangian,scalarJet,
    embed,lowJet,w,← Finsupp.single_add]
  have hc : (C (1/2 : ℚ) : Jet (R := ℚ) (A := Unit) (ι := Unit))^2*4=1 := by
    calc
      _ = C (((1/2 : ℚ)^2)*4) := by simp only [map_mul,map_pow,map_ofNat]
      _ = 1 := by norm_num
  calc
    _ = (C (1/2 : ℚ)^2*4)*X ((),Finsupp.single () 2) := by
      simp only [one_div]
      ring1
    _ = _ := by rw [hc,one_mul]

theorem quadratic_control_momentum : momentum (1/2) quadraticSecondLagrangian () ()= -scalarJet 3 := by
  simp only [momentum,Fintype.sum_unique,quadratic_control_p,zero_sub]
  change -(total () (q (1/2) quadraticSecondLagrangian () () ()))= -scalarJet 3
  rw [quadratic_control_q,total_scalarJet]

theorem quadratic_control_euler : euler (1/2) quadraticSecondLagrangian ()=scalarJet 4 := by
  simp only [euler,Fintype.sum_unique,quadratic_control_lphi,zero_sub]
  change -(total () (momentum (1/2) quadraticSecondLagrangian () ()))=scalarJet 4
  rw [quadratic_control_momentum,map_neg,total_scalarJet,neg_neg]

theorem quadratic_control_euler_nonzero : euler (1/2) quadraticSecondLagrangian ()≠0 := by
  rw [quadratic_control_euler]
  exact MvPolynomial.X_ne_zero _

theorem quadratic_control_noether :
    total () (stress (1/2) quadraticSecondLagrangian (fun _ _ => (1 : ℚ)) () ()) =
      -(scalarJet 4*scalarJet 1) := by
  have h := actual_second_jet_noether (1/2 : ℚ) (by norm_num) quadraticSecondLagrangian
    (fun _ _ => (1 : ℚ)) ()
  simp only [Fintype.sum_unique] at h
  change total () (stress (1/2) quadraticSecondLagrangian (fun _ _ => (1 : ℚ)) () ()) =
    -(euler (1/2) quadraticSecondLagrangian ()*raisedV (fun _ _ => (1 : ℚ)) () ()) at h
  have hv : raisedV (fun _ _ => (1 : ℚ)) () ()=scalarJet 1 := by
    simp only [raisedV,Fintype.sum_unique,map_one,one_mul]
    rfl
  rw [quadratic_control_euler,hv] at h
  exact h

theorem quadratic_control_divergence_nonzero :
    total () (stress (1/2) quadraticSecondLagrangian (fun _ _ => (1 : ℚ)) () ())≠0 := by
  rw [quadratic_control_noether]
  apply neg_ne_zero.mpr
  exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

/-! Ordered-coordinate control: a single off-diagonal w variable contributes
1/2 in each symmetric q slot, rather than 1 in only its original slot. -/

def orderedMixedLagrangian : Low (R := ℚ) (A := Unit) (ι := Fin 2) :=
  X (.inr (.inr ((),(0 : Fin 2),(1 : Fin 2))))

theorem ordered_mixed_control_forward : q (1/2) orderedMixedLagrangian () 0 1=C (1/2 : ℚ) := by
  simp [q,rawQ,orderedMixedLagrangian]

theorem ordered_mixed_control_backward : q (1/2) orderedMixedLagrangian () 1 0=C (1/2 : ℚ) := by
  rw [q_symmetric]
  exact ordered_mixed_control_forward

end
end YMEYM.TwoClosedSecondJetNoether20261014
