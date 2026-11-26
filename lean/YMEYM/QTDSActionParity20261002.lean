import YMEYM.QTDSQuarticAction238
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
Literal polarized kinetic/source Cayley jets.  The inverse is the finite
geometric inverse jet of 1 + Pi^2, not an assumed field equation.  A sign
rescaling of the independent wave variables is compared with the manuscript's
Pi -> -S Pi S involution.  No tree selection rule is an input.
-/
set_option autoImplicit false

namespace YMEYM.QTDSActionParity20261002

open YMEYM.ChiralAction

section Conjugation

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Conjugation by an involutive matrix, as a genuine ring homomorphism. -/
def conjugation (S : Matrix I I R) (hS : S * S = 1) : Matrix I I R →+* Matrix I I R where
  toFun M := S * M * S
  map_zero' := by simp
  map_one' := by simpa using hS
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' M N := by
    change S * (M * N) * S = (S * M * S) * (S * N * S)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S, hS, Matrix.one_mul]

theorem conjugation_smul (S : Matrix I I R) (hS : S * S = 1) (c : R) (M : Matrix I I R) :
    conjugation S hS (c • M) = c • conjugation S hS M := by
  change S * (c • M) * S = c • (S * M * S)
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem trace_conjugation (S : Matrix I I R) (hS : S * S = 1) (M : Matrix I I R) :
    Matrix.trace (conjugation S hS M) = Matrix.trace M := by
  change Matrix.trace (S * M * S) = Matrix.trace M
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS, Matrix.one_mul]

end Conjugation

section Waves

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}

abbrev Series (K : Type*) (n : ℕ) := MvPowerSeries (Fin n) K

/-- Constant color matrices embedded entrywise in the actual plane-wave ring. -/
noncomputable def liftMatrix (M : Matrix I I K) : Matrix I I (Series K n) :=
  (MvPowerSeries.C : K →+* Series K n).mapMatrix M

/-- Independent positional incoming waves, with arbitrary color matrices. -/
noncomputable def waveField (L : Fin n → Matrix I I K) (w : Fin n → K) :
    Matrix I I (Series K n) :=
  ∑ j, (w j • (MvPowerSeries.X j : Series K n)) • liftMatrix (n := n) (L j)

/-- Sign under Pi -> -S Pi S: a diagonal leaf is odd. -/
def leafSign (d : Fin n → Bool) (j : Fin n) : K := if d j then -1 else 1

noncomputable def rescaleMatrix (a : Fin n → K) :
    Matrix I I (Series K n) →+* Matrix I I (Series K n) :=
  (MvPowerSeries.rescale a).mapMatrix

theorem rescale_C (a : Fin n → K) (c : K) :
    MvPowerSeries.rescale a (MvPowerSeries.C c) = MvPowerSeries.C c := by
  ext m
  simp only [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]

theorem rescale_X (a : Fin n → K) (j : Fin n) :
    MvPowerSeries.rescale a (MvPowerSeries.X j) = a j • MvPowerSeries.X j := by
  ext m
  simp only [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_X,
    MvPowerSeries.coeff_smul]
  by_cases hm : m = Finsupp.single j 1
  · simp [hm]
  · simp [hm]

theorem rescale_smul (a : Fin n → K) (c : K) (f : Series K n) :
    MvPowerSeries.rescale a (c • f) = c • MvPowerSeries.rescale a f := by
  ext m
  simp only [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_smul]
  ring

theorem rescaleMatrix_smul (a : Fin n → K) (f : Series K n)
    (M : Matrix I I (Series K n)) :
    rescaleMatrix a (f • M) = MvPowerSeries.rescale a f • rescaleMatrix a M := by
  apply Matrix.ext
  intro i j
  change MvPowerSeries.rescale a (f * M i j) =
    MvPowerSeries.rescale a f * MvPowerSeries.rescale a (M i j)
  exact map_mul _ _ _

theorem rescaleMatrix_lift (a : Fin n → K) (M : Matrix I I K) :
    rescaleMatrix a (liftMatrix (n := n) M) = liftMatrix M := by
  apply Matrix.ext
  intro i j
  exact rescale_C a (M i j)

theorem waveField_rescale (a w : Fin n → K) (L : Fin n → Matrix I I K) :
    rescaleMatrix a (waveField L w) = waveField L (fun j => a j * w j) := by
  simp only [waveField, map_sum, rescaleMatrix_smul, rescaleMatrix_lift,
    rescale_smul, rescale_X, smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem liftMatrix_mul (M N : Matrix I I K) :
    liftMatrix (n := n) (M * N) = liftMatrix M * liftMatrix N :=
  map_mul _ _ _

theorem liftMatrix_neg (M : Matrix I I K) :
    liftMatrix (n := n) (-M) = -liftMatrix M := map_neg _ _

theorem liftMatrix_involution (S : Matrix I I K) (hS : S * S = 1) :
    liftMatrix (n := n) S * liftMatrix S = 1 := by
  rw [← liftMatrix_mul, hS]
  exact map_one _

theorem waveField_conjugation (S : Matrix I I K) (hS : S * S = 1)
    (L : Fin n → Matrix I I K) (w : Fin n → K) :
    conjugation (liftMatrix S) (liftMatrix_involution (n := n) S hS) (waveField L w) =
      waveField (fun j => S * L j * S) w := by
  simp only [waveField, map_sum, conjugation_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change liftMatrix S * liftMatrix (L j) * liftMatrix S = liftMatrix (S * L j * S)
  rw [liftMatrix_mul, liftMatrix_mul]

theorem waveField_sector_rescale (S : Matrix I I K) (hS : S * S = 1)
    (L : Fin n → Matrix I I K) (d : Fin n → Bool)
    (hL : ∀ j, S * L j * S = if d j then L j else -L j) (w : Fin n → K) :
    rescaleMatrix (leafSign d) (waveField L w) =
      -conjugation (liftMatrix S) (liftMatrix_involution (n := n) S hS) (waveField L w) := by
  rw [waveField_rescale, waveField_conjugation S hS]
  simp only [waveField, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hL j]
  cases hd : d j <;> simp [leafSign, hd, liftMatrix_neg]

theorem waveField_derivative (L : Fin n → Matrix I I K) (w : Fin n → K) :
    (wD w).matrix (waveField L (fun _ => 1)) = waveField L w := by
  apply Matrix.ext
  intro i j
  simp only [Der.matrix_apply, waveField, Matrix.sum_apply, Matrix.smul_apply,
    one_smul]
  rw [Der.map_sum]
  apply Finset.sum_congr rfl
  intro a _
  change wD w ((MvPowerSeries.X a : Series K n) * MvPowerSeries.C (L a i j)) =
    (w a • MvPowerSeries.X a) * MvPowerSeries.C (L a i j)
  rw [mul_comm (MvPowerSeries.X a), ← MvPowerSeries.smul_eq_C_mul,
    wD_smul, wD_X, MvPowerSeries.smul_eq_C_mul]
  simp [MvPowerSeries.smul_eq_C_mul, mul_comm, mul_left_comm]

end Waves

section GeometricJet

variable {A B : Type*} [Ring A] [Ring B]

/-- Literal finite geometric inverse jet of `1 + Pi^2`. -/
def inverseJet (m : ℕ) (P : A) : A := ∑ r ∈ Finset.range (m + 1), (-P ^ 2) ^ r

theorem inverseJet_right (m : ℕ) (P : A) :
    inverseJet m P * (1 + P ^ 2) = 1 - (-P ^ 2) ^ (m + 1) := by
  simpa only [inverseJet, sub_neg_eq_add] using geom_sum_mul_neg (-P ^ 2) (m + 1)

theorem inverseJet_left (m : ℕ) (P : A) :
    (1 + P ^ 2) * inverseJet m P = 1 - (-P ^ 2) ^ (m + 1) := by
  simpa only [inverseJet, sub_neg_eq_add] using mul_neg_geom_sum (-P ^ 2) (m + 1)

theorem inverseJet_map (f : A →+* B) (m : ℕ) (P : A) :
    f (inverseJet m P) = inverseJet m (f P) := by
  simp only [inverseJet, map_sum, map_pow, map_neg]

theorem inverseJet_neg (m : ℕ) (P : A) : inverseJet m (-P) = inverseJet m P := by
  simp only [inverseJet, neg_sq]

end GeometricJet

section JetDegree

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}

theorem homogeneous_zero (r : ℕ) :
    (0 : Series K n).IsHomogeneous r := by
  rw [MvPowerSeries.isHomogeneous_iff_eq_homogeneousComponent]
  simp

theorem homogeneous_sum {J : Type*} (s : Finset J) (f : J → Series K n) (r : ℕ)
    (hf : ∀ j ∈ s, (f j).IsHomogeneous r) :
    (∑ j ∈ s, f j).IsHomogeneous r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact homogeneous_zero r
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact MvPowerSeries.IsHomogeneous.add (hf j (Finset.mem_insert_self j s))
      (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))

theorem homogeneous_smul (c : K) {f : Series K n} {r : ℕ}
    (hf : f.IsHomogeneous r) : (c • f).IsHomogeneous r := by
  rw [MvPowerSeries.isHomogeneous_iff_eq_homogeneousComponent] at hf ⊢
  rw [map_smul, ← hf]

theorem homogeneous_neg {f : Series K n} {r : ℕ} (hf : f.IsHomogeneous r) :
    (-f).IsHomogeneous r := by
  rw [MvPowerSeries.isHomogeneous_iff_eq_homogeneousComponent] at hf ⊢
  rw [map_neg, ← hf]

theorem homogeneous_C (c : K) : (MvPowerSeries.C c : Series K n).IsHomogeneous 0 := by
  rw [MvPowerSeries.isHomogeneous_iff_eq_homogeneousComponent]
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_C]
  by_cases hd : d = 0 <;> simp [hd, Finsupp.degree_eq_zero_iff]

theorem homogeneous_X (j : Fin n) : (MvPowerSeries.X j : Series K n).IsHomogeneous 1 := by
  rw [MvPowerSeries.isHomogeneous_iff_eq_homogeneousComponent]
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_X]
  by_cases hd : d = Finsupp.single j 1 <;> simp [hd]

/-- Entrywise degree support in the genuine matrix ring. -/
def HomogeneousMatrix (M : Matrix I I (Series K n)) (r : ℕ) : Prop :=
  ∀ i j, (M i j).IsHomogeneous r

omit [DecidableEq I] in
theorem homogeneousMatrix_mul {M N : Matrix I I (Series K n)} {r s : ℕ}
    (hM : HomogeneousMatrix M r) (hN : HomogeneousMatrix N s) :
    HomogeneousMatrix (M * N) (r + s) := by
  intro i j
  rw [Matrix.mul_apply]
  exact homogeneous_sum _ _ _ fun a _ => MvPowerSeries.IsHomogeneous.mul (hM i a) (hN a j)

omit [Fintype I] in
theorem homogeneousMatrix_one : HomogeneousMatrix (1 : Matrix I I (Series K n)) 0 := by
  intro i j
  by_cases hij : i = j
  · subst j
    simpa using homogeneous_C (n := n) (1 : K)
  · simp [hij]

omit [Fintype I] [DecidableEq I] in
theorem homogeneousMatrix_neg {M : Matrix I I (Series K n)} {r : ℕ}
    (hM : HomogeneousMatrix M r) : HomogeneousMatrix (-M) r :=
  fun i j => homogeneous_neg (hM i j)

theorem homogeneousMatrix_pow {M : Matrix I I (Series K n)} {r : ℕ}
    (hM : HomogeneousMatrix M r) (k : ℕ) : HomogeneousMatrix (M ^ k) (r * k) := by
  induction k with
  | zero => simpa using (homogeneousMatrix_one (K := K) (I := I) (n := n))
  | succ k ih =>
    simpa [pow_succ, Nat.mul_succ] using homogeneousMatrix_mul ih hM

theorem waveField_homogeneous (L : Fin n → Matrix I I K) (w : Fin n → K) :
    HomogeneousMatrix (waveField L w) 1 := by
  intro i j
  simp only [waveField, Matrix.sum_apply, Matrix.smul_apply, liftMatrix,
    RingHom.mapMatrix_apply]
  apply homogeneous_sum
  intro a _
  change ((w a • (MvPowerSeries.X a : Series K n)) *
    MvPowerSeries.C (L a i j)).IsHomogeneous 1
  exact MvPowerSeries.IsHomogeneous.mul
    (homogeneous_smul (w a) (homogeneous_X a)) (homogeneous_C (L a i j))

theorem inverseJet_remainder_homogeneous (L : Fin n → Matrix I I K) (m : ℕ) :
    HomogeneousMatrix ((-(waveField L (fun _ => 1)) ^ 2) ^ (m + 1)) (2 * (m + 1)) := by
  exact homogeneousMatrix_pow
    (homogeneousMatrix_neg (homogeneousMatrix_pow (waveField_homogeneous L _) 2)) (m + 1)

/-- Both inverse errors have no coefficient below degree `2*(m+1)`. -/
theorem inverseJet_low_degree (L : Fin n → Matrix I I K) (m : ℕ)
    (d : Fin n →₀ ℕ) (hd : Finsupp.degree d < 2 * (m + 1)) (i j : I) :
    MvPowerSeries.coeff d
      ((inverseJet m (waveField L (fun _ => 1)) * (1 + (waveField L (fun _ => 1)) ^ 2) :
        Matrix I I (Series K n)) i j) =
      MvPowerSeries.coeff d ((1 : Matrix I I (Series K n)) i j) ∧
    MvPowerSeries.coeff d
      (((1 + (waveField L (fun _ => 1)) ^ 2) * inverseJet m (waveField L (fun _ => 1)) :
        Matrix I I (Series K n)) i j) =
      MvPowerSeries.coeff d ((1 : Matrix I I (Series K n)) i j) := by
  have hz := MvPowerSeries.IsHomogeneous.coeff_eq_zero
    (inverseJet_remainder_homogeneous L m i j) (Nat.ne_of_lt hd)
  simp only [inverseJet_right, inverseJet_left, Matrix.sub_apply,
    map_sub, hz, sub_zero, and_self]

theorem degree_sqf : Finsupp.degree (sqf n) = n := by
  rw [Finsupp.degree_eq_sum]
  simp [sqf_apply]

/-- Truncation at `m=n` agrees with a two-sided inverse through the exact
squarefree degree used to read all n-leaf vertices. -/
theorem inverseJet_squarefree_certificate (L : Fin n → Matrix I I K) (i j : I) :
    MvPowerSeries.coeff (sqf n)
      ((inverseJet n (waveField L (fun _ => 1)) * (1 + (waveField L (fun _ => 1)) ^ 2) :
        Matrix I I (Series K n)) i j) =
      MvPowerSeries.coeff (sqf n) ((1 : Matrix I I (Series K n)) i j) ∧
    MvPowerSeries.coeff (sqf n)
      (((1 + (waveField L (fun _ => 1)) ^ 2) * inverseJet n (waveField L (fun _ => 1)) :
        Matrix I I (Series K n)) i j) =
      MvPowerSeries.coeff (sqf n) ((1 : Matrix I I (Series K n)) i j) := by
  apply inverseJet_low_degree L n
  rw [degree_sqf]
  omega

end JetDegree

section Action

variable {K I q : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype q] {n : ℕ}

/-- The actual differentiated Cayley current in the finite inverse jet. -/
noncomputable def currentJet (L : Fin n → Matrix I I K) (w : Fin n → K) (m : ℕ) :
    Matrix I I (Series K n) :=
  waveField L w * inverseJet m (waveField L (fun _ => 1))

/-- The literal full kinetic action, including its original one-half. -/
noncomputable def kineticJet (g : Matrix q q K) (im : K) (p : Fin n → q → K)
    (L : Fin n → Matrix I I K) (m : ℕ) : Series K n :=
  (1 / 2 : K) • ∑ μ, ∑ ν, g μ ν • Matrix.trace
    (currentJet L (fun j => im * p j μ) m * currentJet L (fun j => im * p j ν) m)

/-- The literal once-inserted quartic source, including its original 1/48. -/
noncomputable def sourceJet (L : Fin n → Matrix I I K) (t : Fin n → K) (m : ℕ) :
    Series K n := (1 / 48 : K) • Matrix.trace ((currentJet L t m) ^ 4)

theorem rescale_trace (a : Fin n → K) (M : Matrix I I (Series K n)) :
    MvPowerSeries.rescale a (Matrix.trace M) = Matrix.trace (rescaleMatrix a M) :=
  AddMonoidHom.map_trace _ _

theorem inverseJet_sector_rescale (S : Matrix I I K) (hS : S * S = 1)
    (L : Fin n → Matrix I I K) (d : Fin n → Bool)
    (hL : ∀ j, S * L j * S = if d j then L j else -L j) (m : ℕ) :
    rescaleMatrix (leafSign d) (inverseJet m (waveField L (fun _ => 1))) =
      conjugation (liftMatrix S) (liftMatrix_involution (n := n) S hS)
        (inverseJet m (waveField L (fun _ => 1))) := by
  rw [inverseJet_map, waveField_sector_rescale S hS L d hL,
    inverseJet_neg, inverseJet_map]

theorem currentJet_sector_rescale (S : Matrix I I K) (hS : S * S = 1)
    (L : Fin n → Matrix I I K) (d : Fin n → Bool)
    (hL : ∀ j, S * L j * S = if d j then L j else -L j) (w : Fin n → K) (m : ℕ) :
    rescaleMatrix (leafSign d) (currentJet L w m) =
      -conjugation (liftMatrix S) (liftMatrix_involution (n := n) S hS) (currentJet L w m) := by
  unfold currentJet
  rw [map_mul, waveField_sector_rescale S hS L d hL,
    inverseJet_sector_rescale S hS L d hL, neg_mul, ← map_mul]

theorem kineticJet_sector_invariant (S : Matrix I I K) (hS : S * S = 1)
    (L : Fin n → Matrix I I K) (d : Fin n → Bool)
    (hL : ∀ j, S * L j * S = if d j then L j else -L j)
    (g : Matrix q q K) (im : K) (p : Fin n → q → K) (m : ℕ) :
    MvPowerSeries.rescale (leafSign d) (kineticJet g im p L m) = kineticJet g im p L m := by
  unfold kineticJet
  rw [rescale_smul]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ν _
  rw [rescale_smul, rescale_trace, map_mul,
    currentJet_sector_rescale S hS L d hL, currentJet_sector_rescale S hS L d hL,
    neg_mul_neg, ← map_mul, trace_conjugation]

theorem sourceJet_sector_invariant (S : Matrix I I K) (hS : S * S = 1)
    (L : Fin n → Matrix I I K) (d : Fin n → Bool)
    (hL : ∀ j, S * L j * S = if d j then L j else -L j) (t : Fin n → K) (m : ℕ) :
    MvPowerSeries.rescale (leafSign d) (sourceJet L t m) = sourceJet L t m := by
  unfold sourceJet
  rw [rescale_smul, rescale_trace, map_pow, currentJet_sector_rescale S hS L d hL]
  have hn : (-conjugation (liftMatrix S) (liftMatrix_involution (n := n) S hS)
      (currentJet L t m)) ^ 4 =
      (conjugation (liftMatrix S) (liftMatrix_involution (n := n) S hS)
        (currentJet L t m)) ^ 4 := by noncomm_ring
  rw [hn, ← map_pow, trace_conjugation]

end Action

section Coefficients

variable {K : Type*} [Field K] {n : ℕ}

theorem leafSign_prod (d : Fin n → Bool) :
    (∏ j, leafSign (K := K) d j) = (-1 : K) ^ (Finset.univ.filter fun j => d j).card := by
  simp only [leafSign, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

theorem coeff_sqf_rescale (a : Fin n → K) (f : Series K n) :
    MvPowerSeries.coeff (sqf n) (MvPowerSeries.rescale a f) =
      (∏ j, a j) * MvPowerSeries.coeff (sqf n) f := by
  rw [MvPowerSeries.coeff_rescale, Finsupp.prod_fintype _ _ (by simp)]
  simp only [sqf_apply, pow_one]

theorem coeff_sqf_eq_zero_of_invariant [CharZero K] (d : Fin n → Bool)
    (f : Series K n) (hf : MvPowerSeries.rescale (leafSign d) f = f)
    (hodd : Odd (Finset.univ.filter fun j => d j).card) :
    MvPowerSeries.coeff (sqf n) f = 0 := by
  have h := congrArg (MvPowerSeries.coeff (sqf n)) hf
  rw [coeff_sqf_rescale, leafSign_prod, hodd.neg_one_pow, neg_one_mul] at h
  have htwo : (2 : K) * MvPowerSeries.coeff (sqf n) f = 0 := by linear_combination -h
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

end Coefficients

section Selection

variable {K I q : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype q] {n : ℕ}

/-- Original kinetic/source vertices with an odd number of diagonal external
leaves vanish.  The input is only the actual matrix sector of each wave. -/
theorem actual_action_odd_diagonal_zero (S : Matrix I I K) (hS : S * S = 1)
    (L : Fin n → Matrix I I K) (d : Fin n → Bool)
    (hL : ∀ j, S * L j * S = if d j then L j else -L j)
    (hodd : Odd (Finset.univ.filter fun j => d j).card)
    (g : Matrix q q K) (im : K) (p : Fin n → q → K) (t : Fin n → K) (m : ℕ) :
    MvPowerSeries.coeff (sqf n) (kineticJet g im p L m) = 0 ∧
      MvPowerSeries.coeff (sqf n) (sourceJet L t m) = 0 := by
  exact ⟨coeff_sqf_eq_zero_of_invariant d _
    (kineticJet_sector_invariant S hS L d hL g im p m) hodd,
    coeff_sqf_eq_zero_of_invariant d _ (sourceJet_sector_invariant S hS L d hL t m) hodd⟩

/-- The actual n=2 polarized kinetic/source coefficient has no diagonal to
off-diagonal mixed term, for every finite geometric truncation. -/
theorem actual_action_two_no_mixing (S : Matrix I I K) (hS : S * S = 1)
    (A B : Matrix I I K) (hA : S * A * S = A) (hB : S * B * S = -B)
    (g : Matrix q q K) (im : K) (p : Fin 2 → q → K) (t : Fin 2 → K) (m : ℕ) :
    MvPowerSeries.coeff (sqf 2) (kineticJet g im p ![A, B] m) = 0 ∧
      MvPowerSeries.coeff (sqf 2) (sourceJet ![A, B] t m) = 0 := by
  apply actual_action_odd_diagonal_zero S hS ![A, B] ![true, false]
  · intro j
    fin_cases j <;> simp [hA, hB]
  · decide

end Selection

section FreeTracePairing

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

omit [CharZero K] in
theorem conjugation_involutive (S : Matrix I I K) (hS : S * S = 1) (M : Matrix I I K) :
    conjugation S hS (conjugation S hS M) = M := by
  change S * (S * M * S) * S = M
  simp only [← Matrix.mul_assoc]
  rw [hS, Matrix.one_mul, Matrix.mul_assoc, hS, Matrix.mul_one]

/-- Orthogonality of the two actual involution eigenspaces for the trace pairing. -/
theorem trace_sectors_orthogonal (S : Matrix I I K) (hS : S * S = 1)
    (A B : Matrix I I K) (hA : conjugation S hS A = A)
    (hB : conjugation S hS B = -B) : Matrix.trace (A * B) = 0 := by
  have ht := trace_conjugation S hS (A * B)
  rw [map_mul, hA, hB, Matrix.mul_neg, Matrix.trace_neg] at ht
  have htwo : (2 : K) * Matrix.trace (A * B) = 0 := by linear_combination -ht
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

noncomputable def positivePart (S M : Matrix I I K) : Matrix I I K :=
  (1 / 2 : K) • (M + S * M * S)

noncomputable def negativePart (S M : Matrix I I K) : Matrix I I K :=
  (1 / 2 : K) • (M - S * M * S)

omit [CharZero K] in
theorem positivePart_fixed (S : Matrix I I K) (hS : S * S = 1) (M : Matrix I I K) :
    conjugation S hS (positivePart S M) = positivePart S M := by
  change conjugation S hS ((1 / 2 : K) • (M + conjugation S hS M)) = _
  rw [conjugation_smul, map_add, conjugation_involutive]
  unfold positivePart
  rw [add_comm]
  rfl

omit [CharZero K] in
theorem negativePart_negated (S : Matrix I I K) (hS : S * S = 1) (M : Matrix I I K) :
    conjugation S hS (negativePart S M) = -negativePart S M := by
  change conjugation S hS ((1 / 2 : K) • (M - conjugation S hS M)) = _
  rw [conjugation_smul, map_sub, conjugation_involutive]
  unfold negativePart
  rw [← smul_neg, neg_sub]
  rfl

omit [DecidableEq I] in
theorem sector_parts_sum (S M : Matrix I I K) : positivePart S M + negativePart S M = M := by
  apply Matrix.ext
  intro i j
  simp only [positivePart, negativePart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  field_simp
  ring

/-- The positive block of the literal trace pairing has no hidden null space. -/
theorem trace_positive_nondegenerate (S : Matrix I I K) (hS : S * S = 1)
    (M : Matrix I I K) (hM : conjugation S hS M = M)
    (hpair : ∀ N, conjugation S hS N = N → Matrix.trace (M * N) = 0) : M = 0 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro N
  have hp := hpair (positivePart S N) (positivePart_fixed S hS N)
  have hn := trace_sectors_orthogonal S hS M (negativePart S N) hM
    (negativePart_negated S hS N)
  rw [← sector_parts_sum S N, Matrix.mul_add, Matrix.trace_add, hp, hn]
  simp

/-- The negative block is nondegenerate as well; no physical-state sum is assumed. -/
theorem trace_negative_nondegenerate (S : Matrix I I K) (hS : S * S = 1)
    (M : Matrix I I K) (hM : conjugation S hS M = -M)
    (hpair : ∀ N, conjugation S hS N = -N → Matrix.trace (M * N) = 0) : M = 0 := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro N
  have hp : Matrix.trace (M * positivePart S N) = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_sectors_orthogonal S hS (positivePart S N) M (positivePart_fixed S hS N) hM
  have hn := hpair (negativePart S N) (negativePart_negated S hS N)
  rw [← sector_parts_sum S N, Matrix.mul_add, Matrix.trace_add, hp, hn]
  simp

omit [CharZero K] [Fintype I] [DecidableEq I] in
/-- Under the nondegenerate trace identification the free scalar kernel `c`
has a two-sided inverse on matrices.  The required pole exclusion is explicit. -/
theorem scalar_kernel_inverse (c : K) (hc : c ≠ 0) (M : Matrix I I K) :
    c⁻¹ • (c • M) = M ∧ c • (c⁻¹ • M) = M := by
  simp [smul_smul, hc]

omit [CharZero K] in
/-- This actual inverse preserves each color sector, so it cannot join a
diagonal to an off-diagonal edge.  This is free matrix algebra, not LSZ. -/
theorem scalar_kernel_inverse_preserves_sector (S : Matrix I I K) (hS : S * S = 1)
    (c ε : K) (M : Matrix I I K) (hM : conjugation S hS M = ε • M) :
    conjugation S hS (c⁻¹ • M) = ε • (c⁻¹ • M) := by
  rw [conjugation_smul, hM, smul_comm]

end FreeTracePairing

section FiniteForest

variable {V : Type*} [Fintype V]

/-- A finite forest whose degrees are all even has no edge.  This is the
literal diagonal-edge subforest obstruction used in the manuscript. -/
theorem finite_forest_even_degree_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (heven : ∀ v, Even (G.degree v)) : G = ⊥ := by
  apply SimpleGraph.ext
  funext a b
  apply propext
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hab
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬p.Nil := by
    intro hn
    have hl := hmax a b (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)
      (by simpa using G.ne_of_adj hab)
    have hz : p.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hn
    simp [hz] at hl
  have hdeg : G.degree u = 1 := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨_, p.adj_snd hnil, fun w hadj => ?_⟩
    apply hG.eq_snd_of_adj_start hp hadj
    have hnot : ¬(p.cons hadj.symm).IsPath := by
      intro hcons
      have hl := hmax w v _ hcons
      simp only [SimpleGraph.Walk.length_cons] at hl
      omega
    by_contra hw
    exact hnot (hp.cons hw)
  have hh := heven u
  rw [hdeg] at hh
  norm_num at hh

end FiniteForest

section LiteralVertexForest

variable {K I q V : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
  [Fintype q] [Fintype V]

/-- A colored tree term with only off-diagonal external leaves has no
diagonal internal edge.  The incidence dictionary counts diagonal local
leaves; parity is derived from the literal action, never supplied as an input.
`H` is the diagonal-edge subgraph of the original acyclic graph `G`. -/
theorem literal_vertex_forest_no_diagonal (G H : SimpleGraph V) [DecidableRel H.Adj]
    (hG : G.IsAcyclic) (hHG : H ≤ G)
    (S : Matrix I I K) (hS : S * S = 1) (nv mv : V → ℕ)
    (L : ∀ v, Fin (nv v) → Matrix I I K) (d : ∀ v, Fin (nv v) → Bool)
    (hL : ∀ v j, S * L v j * S = if d v j then L v j else -L v j)
    (hdict : ∀ v, (Finset.univ.filter fun j => d v j).card = H.degree v)
    (g : Matrix q q K) (im : K) (p : ∀ v, Fin (nv v) → q → K)
    (t : ∀ v, Fin (nv v) → K)
    (hactive : ∀ v,
      MvPowerSeries.coeff (sqf (nv v)) (kineticJet g im (p v) (L v) (mv v)) ≠ 0 ∨
      MvPowerSeries.coeff (sqf (nv v)) (sourceJet (L v) (t v) (mv v)) ≠ 0) : H = ⊥ := by
  apply finite_forest_even_degree_empty H (hG.anti hHG)
  intro v
  rcases Nat.even_or_odd (H.degree v) with he | ho
  · exact he
  · have hodd : Odd (Finset.univ.filter fun j => d v j).card := by rwa [hdict v]
    have hz := actual_action_odd_diagonal_zero S hS (L v) (d v) (hL v)
      hodd g im (p v) (t v) (mv v)
    rcases hactive v with hk | hs
    · exact False.elim (hk hz.1)
    · exact False.elim (hs hz.2)

end LiteralVertexForest

end YMEYM.QTDSActionParity20261002
