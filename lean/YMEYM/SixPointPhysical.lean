import YMEYM.CayleyEndpoint

/-!
# The physical five-state source from the complete recursive six-input vector

Paper v1.14 `eq:cn-definition`, `eq:vector`, `eq:main`, `eq:five-state-normalization`.
The data below contain only a bilinear metric, momenta, mass-shell conditions,
conservation and excluded propagators. The scalar source relation is deduced
from the ordered tree generator; it is not a field of the data structure.
-/

namespace YMEYM.SixPointPhysical

noncomputable section

variable (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]

structure Endpoint where
  metric : LinearMap.BilinForm K V
  k1 : V
  k2 : V
  k3 : V
  k4 : V
  parent : V
  symmetric : ∀ v w, metric v w = metric w v
  null1 : metric k1 k1 = 0
  null2 : metric k2 k2 = 0
  null3 : metric k3 k3 = 0
  null4 : metric k4 k4 = 0
  nullParent : metric parent parent = 0
  conserved : k1+k2+k3+k4+parent = 0
  channel1 : metric (k2+k3+k4) (k2+k3+k4) ≠ 0
  channel2 : metric (k1+k3+k4) (k1+k3+k4) ≠ 0
  channel3 : metric (k1+k2+k4) (k1+k2+k4) ≠ 0
  channel4 : metric (k1+k2+k3) (k1+k2+k3) ≠ 0
  mixed0 : metric k1 k2+metric k3 k4 ≠ 0
  mixed1 : metric k1 k3+metric k2 k4 ≠ 0
  mixed2 : metric k1 k4+metric k2 k3 ≠ 0

variable {K V}

def invariantCoordinates (d : Endpoint K V) : Fin 5 → K :=
  ![2*d.metric d.k1 d.k2, 2*d.metric d.k1 d.k3, 2*d.metric d.k1 d.k4,
    2*d.metric d.k2 d.k3, 2*d.metric d.k2 d.k4]

def parentCharges (d : Endpoint K V) : Fin 4 → K :=
  ![2*d.metric d.k1 d.parent, 2*d.metric d.k2 d.parent,
    2*d.metric d.k3 d.parent, 2*d.metric d.k4 d.parent]

/-- This vector calls the actual Cayley current generator for each ordering. -/
def finiteAmplitudes (d : Endpoint K V) : Fin 6 → K :=
  CayleyEndpoint.recursiveVector d.metric d.k1 d.k2 d.k3 d.k4 d.parent

theorem hard_pair_sum (d : Endpoint K V) :
    d.metric d.k1 d.k2+d.metric d.k1 d.k3+d.metric d.k1 d.k4+
      d.metric d.k2 d.k3+d.metric d.k2 d.k4+d.metric d.k3 d.k4 = 0 := by
  have hp : d.parent = -(d.k1+d.k2+d.k3+d.k4) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact d.conserved
  have h := d.nullParent
  rw [hp] at h
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
    d.null1, d.null2, d.null3, d.null4, d.symmetric d.k2 d.k1,
    d.symmetric d.k3 d.k1, d.symmetric d.k3 d.k2, d.symmetric d.k4 d.k1,
    d.symmetric d.k4 d.k2, d.symmetric d.k4 d.k3] at h
  linear_combination h/2

theorem coordinate_domain (d : Endpoint K V) :
    let a := invariantCoordinates d
    a 1+a 2+a 3+a 4 ≠ 0 ∧ a 1+a 4 ≠ 0 ∧ a 2+a 3 ≠ 0 := by
  simp only [invariantCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hs := hard_pair_sum d
  refine ⟨?_,?_,?_⟩
  · intro hz
    apply d.mixed0
    linear_combination hs-hz/2
  · intro hz
    apply d.mixed1
    linear_combination hz/2
  · intro hz
    apply d.mixed2
    linear_combination hz/2

theorem charge_dictionary (d : Endpoint K V) :
    let a := invariantCoordinates d
    SixPointScalar.charges (a 0) (a 1) (a 2) (a 3) (a 4) = parentCharges d := by
  have hp : d.parent = -(d.k1+d.k2+d.k3+d.k4) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact d.conserved
  have hs := hard_pair_sum d
  ext i
  fin_cases i <;>
    simp [invariantCoordinates, SixPointScalar.charges, parentCharges, hp, map_add,
      map_neg, d.null1, d.null2, d.null3, d.null4, d.symmetric d.k2 d.k1,
      d.symmetric d.k3 d.k1, d.symmetric d.k3 d.k2, d.symmetric d.k4 d.k1,
      d.symmetric d.k4 d.k2, d.symmetric d.k4 d.k3] <;>
    first | (solve | ring) | linear_combination 2*hs

theorem recursive_vector (d : Endpoint K V) :
    let a := invariantCoordinates d
    finiteAmplitudes d = SixPointScalar.finiteVector (a 0) (a 1) (a 2) (a 3) (a 4) :=
  CayleyEndpoint.recursive_vector_eq d.metric d.k1 d.k2 d.k3 d.k4 d.parent d.symmetric
    d.null1 d.null2 d.null3 d.null4 d.nullParent d.conserved d.channel1 d.channel2
    d.channel3 d.channel4 d.mixed0 d.mixed1 d.mixed2

/-- The ordinary and quadratic row actions vanish on the actual finite amplitudes. -/
theorem lower_sources_zero (d : Endpoint K V) :
    let a := invariantCoordinates d
    (SixPointScalar.ordinaryOne (a 0) (a 1) (a 2) (a 3) (a 4) ⬝ᵥ finiteAmplitudes d) = 0 ∧
    (SixPointScalar.ordinaryTwo (a 0) (a 1) (a 2) (a 3) (a 4) ⬝ᵥ finiteAmplitudes d) = 0 ∧
    Matrix.mulVec (SixPointScalar.quadraticRows (a 0) (a 1) (a 2) (a 3) (a 4))
      (finiteAmplitudes d) = 0 := by
  obtain ⟨h0,h1,h2⟩ := coordinate_domain d
  dsimp only
  rw [recursive_vector d]
  exact ⟨(SixPointScalar.ordinary_rows_zero _ _ _ _ _ h0 h1 h2).1,
    (SixPointScalar.ordinary_rows_zero _ _ _ _ _ h0 h1 h2).2,
    SixPointScalar.quadratic_rows_zero _ _ _ _ _ h0 h1 h2⟩

/-- Disk-normalized cubic row of the recursively generated finite vector.
This is a dimension-independent physical-momentum identity on the stated chart. -/
theorem normalized_scalar_seed (d : Endpoint K V) :
    let a := invariantCoordinates d
    let t := parentCharges d
    (SixPointScalar.cubicRow (a 0) (a 1) (a 2) (a 3) (a 4) ⬝ᵥ finiteAmplitudes d)/6 =
      t 0*t 1*t 2*t 3/12 := by
  obtain ⟨h0,h1,h2⟩ := coordinate_domain d
  dsimp only
  rw [recursive_vector d, SixPointScalar.normalized_five_state_source _ _ _ _ _ h0 h1 h2]
  rw [charge_dictionary d]

end

end YMEYM.SixPointPhysical
