import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# Literal Parke--Taylor factors on a contiguous collision path

The source is the cyclic product of successive coordinate differences.
No denominator factorization or boundary residue identity is assumed.
The results concern rational factors/formal Laurent series, not integration,
the geometry of M0,n, or the worldsheet/BG identity.
-/

set_option autoImplicit false
namespace YMEYM.WorldsheetPTBoundary20261005

noncomputable section

section LiteralProducts
variable {R : Type*} [CommRing R]

/-- Open product beginning at `a`, in the literal order of the tail. -/
def chainTail (a : R) : List R → R
  | [] => 1
  | b :: bs => (a - b) * chainTail b bs

/-- Close the same literal product by the last-to-first difference. -/
def closedTail (first a : R) : List R → R
  | [] => a - first
  | b :: bs => (a - b) * closedTail first b bs

/-- Literal cyclic denominator. The empty word convention is immaterial
to every collision theorem, whose words have at least four coordinates. -/
def cyclicDen : List R → R
  | [] => 1
  | a :: bs => closedTail a a bs

theorem closedTail_append_last (first a last : R) (ys : List R) :
    closedTail first a (ys ++ [last]) =
      chainTail a (ys ++ [last]) * (last - first) := by
  induction ys generalizing a with
  | nil => simp [closedTail, chainTail]
  | cons b bs ih => simp only [List.cons_append, closedTail, chainTail, ih]; ring

theorem closedTail_append (first a b : R) (ys zs : List R) :
    closedTail first a (ys ++ b :: zs) =
      chainTail a (ys ++ [b]) * closedTail first b zs := by
  induction ys generalizing a with
  | nil => simp [closedTail, chainTail]
  | cons c cs ih => simp only [List.cons_append, closedTail, chainTail, ih]; ring

theorem chainTail_scale (t a : R) (ys : List R) :
    chainTail (t * a) (ys.map (t * ·)) = t ^ ys.length * chainTail a ys := by
  induction ys generalizing a with
  | nil => simp [chainTail]
  | cons b bs ih =>
    simp only [List.map_cons, chainTail, ih, List.length_cons, pow_succ]
    ring

theorem chainTail_map {S : Type*} [CommRing S] (f : R →+* S) (a : R) (ys : List R) :
    chainTail (f a) (ys.map f) = f (chainTail a ys) := by
  induction ys generalizing a with
  | nil => simp [chainTail]
  | cons b bs ih => simp [chainTail, ih]

theorem closedTail_map {S : Type*} [CommRing S] (f : R →+* S)
    (first a : R) (ys : List R) :
    closedTail (f first) (f a) (ys.map f) = f (closedTail first a ys) := by
  induction ys generalizing a with
  | nil => simp [closedTail]
  | cons b bs ih => simp [closedTail, ih]

theorem cyclicDen_map {S : Type*} [CommRing S] (f : R →+* S) (ys : List R) :
    cyclicDen (ys.map f) = f (cyclicDen ys) := by
  cases ys with
  | nil => simp [cyclicDen]
  | cons a bs => simp [cyclicDen, closedTail_map]

/-- Coordinates `0,t*y_2,...,t*y_(r-1),t,x_1,...,x_m`.
The list `ys` has length `r-2`; the list `xs` has length `m-2`.
Both stable components therefore have at least three marks after adding
their new node. No label permutation is implicit in this definition. -/
def contiguousWord (t : R) (ys : List R) (x : R) (xs : List R) (last : R) : List R :=
  0 :: (ys.map (t * ·) ++ t :: x :: (xs ++ [last]))

theorem contiguousWord_map {S : Type*} [CommRing S] (f : R →+* S)
    (t : R) (ys : List R) (x : R) (xs : List R) (last : R) :
    (contiguousWord t ys x xs last).map f =
      contiguousWord (f t) (ys.map f) (f x) (xs.map f) (f last) := by
  simp [contiguousWord, List.map_map, Function.comp_def]

/-- All lengths, from the literal cyclic product: PT-DEN. -/
theorem cyclicDen_contiguous (t : R) (ys : List R) (x : R) (xs : List R) (last : R) :
    cyclicDen (contiguousWord t ys x xs last) =
      t ^ (ys.length + 1) *
        (chainTail 0 (ys ++ [1]) * (t - x) * chainTail x (xs ++ [last]) * last) := by
  rw [contiguousWord, cyclicDen, closedTail_append]
  simp only [closedTail, closedTail_append_last, sub_zero]
  have hscale := chainTail_scale t 0 (ys ++ [1])
  simp only [mul_zero, List.map_append, List.map_cons, mul_one, List.map_nil,
    List.length_append, List.length_cons, List.length_nil, zero_add] at hscale
  rw [hscale]
  ring

theorem cyclicDen_collapsed (x : R) (xs : List R) (last : R) :
    cyclicDen (0 :: x :: (xs ++ [last])) =
      (-x) * chainTail x (xs ++ [last]) * last := by
  simp only [cyclicDen, closedTail, closedTail_append_last, sub_zero, zero_sub]
  ring

theorem cyclicDen_infinity_node (ys : List R) (node : R) :
    cyclicDen (0 :: (ys ++ [1, node])) =
      chainTail 0 (ys ++ [1]) * (1 - node) * node := by
  change closedTail 0 0 (ys ++ 1 :: [node]) = _
  rw [closedTail_append]
  simp only [closedTail, sub_zero]
  ring

end LiteralProducts

section RationalPT
variable {K : Type*} [Field K]

/-- The reciprocal of the literal cyclic product, in its declared order. -/
def literalPT (word : List K) : K := (cyclicDen word)⁻¹

theorem scaled_literalPT_contiguous (t : K) (ht : t ≠ 0)
    (ys : List K) (x : K) (xs : List K) (last : K) :
    t ^ (ys.length + 1) * literalPT (contiguousWord t ys x xs last) =
      (chainTail 0 (ys ++ [1]) * (t - x) * chainTail x (xs ++ [last]) * last)⁻¹ := by
  rw [literalPT, cyclicDen_contiguous, mul_inv_rev]
  have hp : t ^ (ys.length + 1) ≠ 0 := pow_ne_zero _ ht
  calc
    _ = (t ^ (ys.length + 1) * (t ^ (ys.length + 1))⁻¹) *
        (chainTail 0 (ys ++ [1]) * (t - x) * chainTail x (xs ++ [last]) * last)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hp, one_mul]

theorem scaled_literalPT_infinity_node (u : K) (hu : u ≠ 0) (ys : List K) :
    (u⁻¹) ^ 2 * literalPT (0 :: (ys ++ [1, u⁻¹])) =
      (chainTail 0 (ys ++ [1]) * (u - 1))⁻¹ := by
  have hden : cyclicDen (0 :: (ys ++ [1, u⁻¹])) =
      (u⁻¹) ^ 2 * (chainTail 0 (ys ++ [1]) * (u - 1)) := by
    rw [cyclicDen_infinity_node]
    field_simp
  rw [literalPT, hden, mul_inv_rev]
  have hp : (u⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hu)
  calc
    _ = (((u⁻¹) ^ 2) * ((u⁻¹) ^ 2)⁻¹) *
        (chainTail 0 (ys ++ [1]) * (u - 1))⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hp, one_mul]

/-- Multiplication by the collision Jacobian order gives a single
formal logarithmic pole. The exponent is `r-2=ys.length`. -/
theorem jacobian_order_literalPT_contiguous (t : K) (ht : t ≠ 0)
    (ys : List K) (x : K) (xs : List K) (last : K) :
    t ^ ys.length * literalPT (contiguousWord t ys x xs last) =
      t⁻¹ *
        (chainTail 0 (ys ++ [1]) * (t - x) * chainTail x (xs ++ [last]) * last)⁻¹ := by
  calc
    _ = t⁻¹ * (t ^ (ys.length + 1) * literalPT (contiguousWord t ys x xs last)) := by
      rw [pow_succ]
      field_simp
    _ = _ := by rw [scaled_literalPT_contiguous t ht]

end RationalPT

section FormalBoundary
variable {K : Type*} [Field K]

def laurentConstant : K →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp PowerSeries.C

theorem chainTail_laurentConstant_internal (ys : List K) :
    chainTail 0 (ys.map laurentConstant ++ [1]) =
      laurentConstant (chainTail 0 (ys ++ [1])) := by
  have h := chainTail_map (laurentConstant : K →+* LaurentSeries K) 0 (ys ++ [1])
  rw [List.map_append] at h
  simp only [map_zero, List.map_cons, List.map_nil, map_one] at h
  exact h

theorem chainTail_laurentConstant_external (x : K) (xs : List K) (last : K) :
    chainTail (laurentConstant x) (xs.map laurentConstant ++ [laurentConstant last]) =
      laurentConstant (chainTail x (xs ++ [last])) := by
  simpa only [List.map_append, List.map_cons, List.map_nil] using
    chainTail_map (laurentConstant : K →+* LaurentSeries K) x (xs ++ [last])

/-- The regular denominator is derived from `cyclicDen_contiguous`,
and is not an assumed factorization of a physical boundary object. -/
def regularDenSeries (ys : List K) (x : K) (xs : List K) (last : K) : PowerSeries K :=
  PowerSeries.C (chainTail 0 (ys ++ [1])) * (PowerSeries.X - PowerSeries.C x) *
    PowerSeries.C (chainTail x (xs ++ [last])) * PowerSeries.C last

theorem constantCoeff_regularDenSeries (ys : List K) (x : K) (xs : List K) (last : K) :
    PowerSeries.constantCoeff (regularDenSeries ys x xs last) =
      chainTail 0 (ys ++ [1]) * cyclicDen (0 :: x :: (xs ++ [last])) := by
  simp only [regularDenSeries, map_mul, map_sub, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, zero_sub, cyclicDen_collapsed]
  ring

theorem regularDenSeries_unit (ys : List K) (x : K) (xs : List K) (last : K)
    (hI : chainTail 0 (ys ++ [1]) ≠ 0) (hx : x ≠ 0)
    (hO : chainTail x (xs ++ [last]) ≠ 0) (hlast : last ≠ 0) :
    PowerSeries.constantCoeff (regularDenSeries ys x xs last) ≠ 0 := by
  rw [constantCoeff_regularDenSeries, cyclicDen_collapsed]
  exact mul_ne_zero hI (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hO) hlast)

theorem coe_inv_of_constantCoeff_ne_zero (f : PowerSeries K)
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    ((f⁻¹ : PowerSeries K) : LaurentSeries K) = (f : LaurentSeries K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (PowerSeries.mul_inv_cancel f hf)
  simpa only [map_mul, map_one] using h

theorem laurentX_ne_zero : ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ≠ 0 := by
  intro h
  apply (PowerSeries.X_ne_zero (R := K))
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K))
  simpa only [map_zero] using h

/-- Scaled literal Laurent PT is the image of an actual regular power
series, whose nonzero denominator constant is proved from coordinate
conditions. This is rational/formal regularity, not an integral residue. -/
theorem laurent_scaled_literalPT_contiguous
    (ys : List K) (x : K) (xs : List K) (last : K)
    (hI : chainTail 0 (ys ++ [1]) ≠ 0) (hx : x ≠ 0)
    (hO : chainTail x (xs ++ [last]) ≠ 0) (hlast : last ≠ 0) :
    ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ (ys.length + 1) *
      literalPT (contiguousWord ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
        (ys.map laurentConstant) (laurentConstant x)
        (xs.map laurentConstant) (laurentConstant last)) =
      (((regularDenSeries ys x xs last)⁻¹ : PowerSeries K) : LaurentSeries K) := by
  have hscale := scaled_literalPT_contiguous
    ((PowerSeries.X : PowerSeries K) : LaurentSeries K) laurentX_ne_zero
    (ys.map laurentConstant) (laurentConstant x) (xs.map laurentConstant) (laurentConstant last)
  simp only [List.length_map] at hscale
  rw [hscale,
    coe_inv_of_constantCoeff_ne_zero _ (regularDenSeries_unit ys x xs last hI hx hO hlast)]
  congr 1
  rw [chainTail_laurentConstant_internal, chainTail_laurentConstant_external]
  simp only [regularDenSeries, PowerSeries.coe_mul, PowerSeries.coe_sub,
    laurentConstant, RingHom.comp_apply]

/-- PT-END, extracted from the proved regular representative. -/
theorem constantCoeff_scaled_literalPT_contiguous
    (ys : List K) (x : K) (xs : List K) (last : K) :
    PowerSeries.constantCoeff ((regularDenSeries ys x xs last)⁻¹) =
      (chainTail 0 (ys ++ [1]))⁻¹ * literalPT (0 :: x :: (xs ++ [last])) := by
  rw [PowerSeries.constantCoeff_inv, constantCoeff_regularDenSeries, literalPT, mul_inv_rev]
  ring

def infinityRegularDenSeries (ys : List K) : PowerSeries K :=
  PowerSeries.C (chainTail 0 (ys ++ [1])) * (PowerSeries.X - 1)

theorem constantCoeff_infinityRegularDenSeries (ys : List K) :
    PowerSeries.constantCoeff (infinityRegularDenSeries ys) =
      -(chainTail 0 (ys ++ [1])) := by
  simp [infinityRegularDenSeries]

theorem laurent_scaled_literalPT_infinity_node (ys : List K)
    (hI : chainTail 0 (ys ++ [1]) ≠ 0) :
    (((PowerSeries.X : PowerSeries K) : LaurentSeries K)⁻¹) ^ 2 *
      literalPT (0 :: ((ys.map laurentConstant) ++
        [1, ((PowerSeries.X : PowerSeries K) : LaurentSeries K)⁻¹])) =
      (((infinityRegularDenSeries ys)⁻¹ : PowerSeries K) : LaurentSeries K) := by
  have hf : PowerSeries.constantCoeff (infinityRegularDenSeries ys) ≠ 0 := by
    rw [constantCoeff_infinityRegularDenSeries]
    exact neg_ne_zero.mpr hI
  rw [scaled_literalPT_infinity_node _ laurentX_ne_zero,
    coe_inv_of_constantCoeff_ne_zero _ hf]
  congr 1
  rw [chainTail_laurentConstant_internal]
  simp only [infinityRegularDenSeries, PowerSeries.coe_mul, PowerSeries.coe_sub,
    PowerSeries.coe_one, laurentConstant, RingHom.comp_apply]

/-- In the declared cyclic difference convention the infinity-node
coefficient is minus the open-chain inverse. No FP/orientation choice
has been silently used to remove this sign. -/
theorem constantCoeff_scaled_literalPT_infinity_node (ys : List K) :
    PowerSeries.constantCoeff ((infinityRegularDenSeries ys)⁻¹) =
      -(chainTail 0 (ys ++ [1]))⁻¹ := by
  rw [PowerSeries.constantCoeff_inv, constantCoeff_infinityRegularDenSeries, inv_neg]

theorem coeff_minus_one_of_Xinv_mul_powerSeries (f : PowerSeries K) :
    ((((PowerSeries.X : PowerSeries K) : LaurentSeries K)⁻¹) *
      (f : LaurentSeries K)).coeff (-1) = PowerSeries.constantCoeff f := by
  rw [PowerSeries.coe_X, HahnSeries.inv_single]
  have h := HahnSeries.coeff_single_mul_add
    (r := (1 : K)) (x := (f : LaurentSeries K)) (a := (0 : ℤ)) (b := (-1 : ℤ))
  simp only [inv_one]
  rw [zero_add, one_mul] at h
  have hz := LaurentSeries.coeff_coe_powerSeries f 0
  simp only [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hz
  exact h.trans hz

/-- The rational/formal `t^-1` coefficient of Jacobian order times PT.
This coefficient theorem does not identify an integrated Mellin residue. -/
theorem coeff_minus_one_jacobian_order_literalPT_contiguous
    (ys : List K) (x : K) (xs : List K) (last : K)
    (hI : chainTail 0 (ys ++ [1]) ≠ 0) (hx : x ≠ 0)
    (hO : chainTail x (xs ++ [last]) ≠ 0) (hlast : last ≠ 0) :
    ((((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ ys.length *
      literalPT (contiguousWord ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
        (ys.map laurentConstant) (laurentConstant x)
        (xs.map laurentConstant) (laurentConstant last))).coeff (-1)) =
      (chainTail 0 (ys ++ [1]))⁻¹ * literalPT (0 :: x :: (xs ++ [last])) := by
  have h := laurent_scaled_literalPT_contiguous ys x xs last hI hx hO hlast
  have hlog : ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ ys.length *
      literalPT (contiguousWord ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
        (ys.map laurentConstant) (laurentConstant x)
        (xs.map laurentConstant) (laurentConstant last)) =
      (((PowerSeries.X : PowerSeries K) : LaurentSeries K)⁻¹) *
        (((regularDenSeries ys x xs last)⁻¹ : PowerSeries K) : LaurentSeries K) := by
    rw [← h, pow_succ]
    field_simp
  rw [hlog, coeff_minus_one_of_Xinv_mul_powerSeries,
    constantCoeff_scaled_literalPT_contiguous]

end FormalBoundary

section LiteralJacobian
variable {R : Type*} [CommRing R]

/-- Ordered variables are `(y_2,...,y_(r-1),t)`; the last coordinate is
indexed by `Sum.inr ()`. These are the literal polynomial coordinates
of `(t*y_2,...,t*y_(r-1),t)`, before taking any derivative. -/
def collisionCoordinate (k : ℕ) : (Fin k ⊕ Unit) → MvPolynomial (Fin k ⊕ Unit) R
  | Sum.inl i => MvPolynomial.X (Sum.inr ()) * MvPolynomial.X (Sum.inl i)
  | Sum.inr _ => MvPolynomial.X (Sum.inr ())

def collisionVariables (k : ℕ) (y : Fin k → R) (t : R) : (Fin k ⊕ Unit) → R :=
  Sum.elim y (fun _ => t)

/-- Evaluate the formal partial derivatives of the literal coordinate
polynomials. Thus the triangular matrix is a conclusion, not an input. -/
def collisionJacobian (k : ℕ) (y : Fin k → R) (t : R) :
    Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) R :=
  Matrix.of fun i j => MvPolynomial.eval (collisionVariables k y t)
    (MvPolynomial.pderiv j (collisionCoordinate k i))

theorem collisionJacobian_blocks (k : ℕ) (y : Fin k → R) (t : R) :
    collisionJacobian k y t =
      Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin k => t))
        (Matrix.of fun i (_ : Unit) => y i) 0 (1 : Matrix Unit Unit R) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i = j
      · subst j
        simp [collisionJacobian, collisionCoordinate, collisionVariables, Matrix.fromBlocks,
          Matrix.diagonal]
      · simp [collisionJacobian, collisionCoordinate, collisionVariables, Matrix.fromBlocks,
          Matrix.diagonal, h]
    | inr j =>
      simp [collisionJacobian, collisionCoordinate, collisionVariables, Matrix.fromBlocks]
  | inr i =>
    cases j <;>
      simp [collisionJacobian, collisionCoordinate, Matrix.fromBlocks]

/-- Literal all-dimension triangular Jacobian. With the displayed input
and output order, `k=r-2` and the determinant is `t^(r-2)`. -/
theorem det_collisionJacobian (k : ℕ) (y : Fin k → R) (t : R) :
    (collisionJacobian k y t).det = t ^ k := by
  rw [collisionJacobian_blocks, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_diagonal, Matrix.det_one, mul_one]
  simp

end LiteralJacobian

section MarkedCyclicBoundary
variable {K : Type*} [Field K]

/-- `inl y` is a cluster point with path `t*y`; `inr x` is a hard point
with constant path `x`. The membership mask is part of the source data. -/
def markedPointSeries : (K ⊕ K) → PowerSeries K
  | Sum.inl y => PowerSeries.X * PowerSeries.C y
  | Sum.inr x => PowerSeries.C x

def internalWeight : (K ⊕ K) → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

def internalEdge : (K ⊕ K) → (K ⊕ K) → ℕ
  | Sum.inl _, Sum.inl _ => 1
  | _, _ => 0

def blockEnd : (K ⊕ K) → (K ⊕ K) → ℕ
  | Sum.inl _, Sum.inr _ => 1
  | _, _ => 0

def closedEdgeSum (w : (K ⊕ K) → (K ⊕ K) → ℕ) (first a : K ⊕ K) : List (K ⊕ K) → ℕ
  | [] => w a first
  | b :: bs => w a b + closedEdgeSum w first b bs

omit [Field K] in
theorem internalEdge_add_blockEnd (a b : K ⊕ K) :
    internalEdge a b + blockEnd a b = internalWeight a := by
  cases a <;> cases b <;> rfl

omit [Field K] in
/-- Every cyclic outgoing cluster edge is either internal or exits its
cluster block. This proves the count, rather than assuming a pole bound. -/
theorem internalEdges_add_blockEnds (first a : K ⊕ K) (tail : List (K ⊕ K)) :
    closedEdgeSum internalEdge first a tail + closedEdgeSum blockEnd first a tail =
      internalWeight a + (tail.map internalWeight).sum := by
  induction tail generalizing a with
  | nil => simpa only [closedEdgeSum, List.map_nil, List.sum_nil, Nat.add_zero] using
      internalEdge_add_blockEnd a first
  | cons b bs ih =>
    simp only [closedEdgeSum, List.map_cons, List.sum_cons]
    have hedge := internalEdge_add_blockEnd a b
    have htail := ih b
    omega

omit [Field K] in
theorem internalEdges_le_nodes_sub_two (a : K ⊕ K) (tail : List (K ⊕ K))
    (hblocks : 2 ≤ closedEdgeSum blockEnd a a tail) :
    closedEdgeSum internalEdge a a tail ≤ internalWeight a + (tail.map internalWeight).sum - 2 := by
  have h := internalEdges_add_blockEnds a a tail
  omega

/-- Strip exactly the single factor t from internal edges, while keeping
every crossing and hard edge as its literal linear difference. -/
def regularMarkedEdge : (K ⊕ K) → (K ⊕ K) → PowerSeries K
  | Sum.inl y, Sum.inl z => PowerSeries.C (y - z)
  | Sum.inl y, Sum.inr x => PowerSeries.X * PowerSeries.C y - PowerSeries.C x
  | Sum.inr x, Sum.inl y => PowerSeries.C x - PowerSeries.X * PowerSeries.C y
  | Sum.inr x, Sum.inr z => PowerSeries.C (x - z)

def legalMarkedEdge : (K ⊕ K) → (K ⊕ K) → Prop
  | Sum.inl y, Sum.inl z => y - z ≠ 0
  | Sum.inl _, Sum.inr x => x ≠ 0
  | Sum.inr x, Sum.inl _ => x ≠ 0
  | Sum.inr x, Sum.inr z => x - z ≠ 0

def regularClosedMarked (first a : K ⊕ K) : List (K ⊕ K) → PowerSeries K
  | [] => regularMarkedEdge a first
  | b :: bs => regularMarkedEdge a b * regularClosedMarked first b bs

def legalClosedMarked (first a : K ⊕ K) : List (K ⊕ K) → Prop
  | [] => legalMarkedEdge a first
  | b :: bs => legalMarkedEdge a b ∧ legalClosedMarked first b bs

theorem markedPoint_difference (a b : K ⊕ K) :
    markedPointSeries a - markedPointSeries b =
      PowerSeries.X ^ internalEdge a b * regularMarkedEdge a b := by
  cases a <;> cases b <;>
    simp only [markedPointSeries, internalEdge, regularMarkedEdge, pow_one, pow_zero,
      one_mul, map_sub]
  ring

theorem closedTail_marked_factor (first a : K ⊕ K) (tail : List (K ⊕ K)) :
    closedTail (markedPointSeries first) (markedPointSeries a) (tail.map markedPointSeries) =
      PowerSeries.X ^ closedEdgeSum internalEdge first a tail * regularClosedMarked first a tail := by
  induction tail generalizing a with
  | nil => exact markedPoint_difference a first
  | cons b bs ih =>
    simp only [List.map_cons, closedTail, markedPoint_difference, ih, closedEdgeSum,
      regularClosedMarked, pow_add]
    ring

theorem cyclicDen_marked_factor (a : K ⊕ K) (tail : List (K ⊕ K)) :
    cyclicDen ((a :: tail).map markedPointSeries) =
      PowerSeries.X ^ closedEdgeSum internalEdge a a tail * regularClosedMarked a a tail := by
  exact closedTail_marked_factor a a tail

theorem constantCoeff_regularMarkedEdge_ne_zero (a b : K ⊕ K) (h : legalMarkedEdge a b) :
    PowerSeries.constantCoeff (regularMarkedEdge a b) ≠ 0 := by
  cases a <;> cases b <;>
    simp only [legalMarkedEdge, regularMarkedEdge, map_sub, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul, zero_sub,
      sub_zero, neg_ne_zero] at h ⊢ <;> exact h

theorem constantCoeff_regularClosedMarked_ne_zero (first a : K ⊕ K) (tail : List (K ⊕ K))
    (h : legalClosedMarked first a tail) :
    PowerSeries.constantCoeff (regularClosedMarked first a tail) ≠ 0 := by
  induction tail generalizing a with
  | nil => exact constantCoeff_regularMarkedEdge_ne_zero a first h
  | cons b bs ih =>
    rw [regularClosedMarked, map_mul]
    exact mul_ne_zero (constantCoeff_regularMarkedEdge_ne_zero a b h.1) (ih b h.2)

/-- Explicit regular representative of Jacobian order times PT when
there are at least two cyclic cluster-to-hard transitions. -/
def separatedRegularPT (a : K ⊕ K) (tail : List (K ⊕ K)) : PowerSeries K :=
  PowerSeries.X ^
    (internalWeight a + (tail.map internalWeight).sum - 2 - closedEdgeSum internalEdge a a tail) *
      (regularClosedMarked a a tail)⁻¹

theorem jacobian_order_literalPT_two_blocks (a : K ⊕ K) (tail : List (K ⊕ K))
    (hblocks : 2 ≤ closedEdgeSum blockEnd a a tail) (hlegal : legalClosedMarked a a tail) :
    ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^
      (internalWeight a + (tail.map internalWeight).sum - 2) *
      literalPT ((a :: tail).map (fun p => ((markedPointSeries p : PowerSeries K) : LaurentSeries K))) =
        ((separatedRegularPT a tail : PowerSeries K) : LaurentSeries K) := by
  let e := closedEdgeSum internalEdge a a tail
  let j := internalWeight a + (tail.map internalWeight).sum - 2
  have hbound : e ≤ j := internalEdges_le_nodes_sub_two a tail hblocks
  have hden := congrArg (HahnSeries.ofPowerSeries ℤ K) (cyclicDen_marked_factor a tail)
  rw [← cyclicDen_map] at hden
  simp only [List.map_map, Function.comp_def, map_mul, map_pow] at hden
  change _ = (HahnSeries.ofPowerSeries ℤ K) (PowerSeries.X ^ (j - e) * (regularClosedMarked a a tail)⁻¹)
  rw [literalPT, hden, mul_inv_rev, map_mul, map_pow]
  rw [coe_inv_of_constantCoeff_ne_zero _ (constantCoeff_regularClosedMarked_ne_zero a a tail hlegal)]
  have hsplit : j = e + (j - e) := by omega
  have hp : (((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ e) ≠ 0 :=
    pow_ne_zero _ laurentX_ne_zero
  change ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ j *
    (((regularClosedMarked a a tail : PowerSeries K) : LaurentSeries K)⁻¹ *
      (((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ e)⁻¹) =
    ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ (j - e) *
    ((regularClosedMarked a a tail : PowerSeries K) : LaurentSeries K)⁻¹
  nth_rw 1 [hsplit]
  rw [pow_add]
  calc
    _ = (((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ e *
        (((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ e)⁻¹) *
        (((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ (j - e) *
          ((regularClosedMarked a a tail : PowerSeries K) : LaurentSeries K)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hp, one_mul]

/-- The t^-1 coefficient vanishes for the actual arbitrary-order literal
product under explicit two-block and edge-coordinate conditions. -/
theorem coeff_minus_one_literalPT_two_blocks (a : K ⊕ K) (tail : List (K ⊕ K))
    (hblocks : 2 ≤ closedEdgeSum blockEnd a a tail) (hlegal : legalClosedMarked a a tail) :
    ((((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^
      (internalWeight a + (tail.map internalWeight).sum - 2) *
      literalPT ((a :: tail).map (fun p => ((markedPointSeries p : PowerSeries K) : LaurentSeries K)))).coeff (-1)) = 0 := by
  rw [jacobian_order_literalPT_two_blocks a tail hblocks hlegal]
  simp only [PowerSeries.coeff_coe, show (-1 : ℤ) < 0 by decide, ite_true]

end MarkedCyclicBoundary

end

end YMEYM.WorldsheetPTBoundary20261005
