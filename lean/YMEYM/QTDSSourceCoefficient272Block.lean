import YMEYM.QTDSSourceCoefficient272Matrix

/-!
# Component 272, module 2 (T2): the alternating Cayley block and its two blocks

Paper `manuscript/paper-v1.15.tex`, `eq:qtds-map` (`Pi = (0 X; Y 0)`, `B = Y (1 + X Y)^{-1}`),
`eq:qtds-operator` (left side `(1/48) Tr[((D^_P Pi) R)^4]|_alt`, `R = (1 + Pi^2)^{-1}`),
`app:qtds-proof` (`eq:qtds-block-current`).

On the position matrices of a momentum word `u` the alternating block field has
`X = startField u J_C b` (positive current table, positions of polarity `b`) and
`Y = startField u J_C (!b)`. `cayleyBlockMap` is the frozen 119 `LocalMap` with these `X, Y` and
the unit `1 + X Y` (Mathlib matrix inverse; `1 + X Y` is unipotent upper triangular). The 119
objects `Pi`, `R`, `blockCurrent = offdiag (D X) (D Y) * R` are used verbatim.

Proved here: the `B` field of this map is the negative current table starting at `!b`
(`cayleyBlockMap_B`), the upper block of `((D^ Pi) R)^4` is the parity projection `b` of the word
matrix of the 236 unpolarised coefficient, the lower block the projection `!b`
(`cayleyBlock_upper`, `cayleyBlock_lower`), and the three normalisations of the rotation sums
(`cayley_alt_trace_eq_treeSum`). The trace is represented by the sum over the open readings of the
root entry (modelling choice of module 1).
-/

set_option autoImplicit false

namespace YMEYM.QTDSSourceCoefficient272

open YMEYM.CayleyTrees YMEYM.QTDSLocalAlgebra119 YMEYM.QTDSWordDerivation121
  YMEYM.QTDSQuarticRecursion131 YMEYM.QTDSQuarticBridge131 YMEYM.QTDSCurrentMap129
  YMEYM.QTDSFourierMatrix YMEYM.QTDSWordPathBridge YMEYM.QTDSPolarizedRoot
  YMEYM.QTDSQuarticTreeSum237

/-! ## 1. Abstract block identities (any ring, any 119 local map) -/

section
variable {A : Type*} [Ring A]

theorem blockCurrent_pow_four (m : LocalMap A) (D : NCDerivation A) :
    (QTDSBlockTrace119.blockCurrent m D) ^ 4 =
      QTDSBlockTrace119.diag2 ((D.apply m.X * m.RY * (D.apply m.Y * m.RX)) ^ 2)
        ((D.apply m.Y * m.RX * (D.apply m.X * m.RY)) ^ 2) := by
  rw [QTDSBlockTrace119.block_current_eq, show (4 : ℕ) = 2 * 2 from rfl,
    QTDSBlockTrace119.offdiag_even_power]

/-- The upper block of `((D Pi) R)^4` is the operator `((D X)(D B) + (D X) B (D X) B)^2`. -/
theorem block_upper (m : LocalMap A) (D : NCDerivation A) :
    ((QTDSBlockTrace119.blockCurrent m D) ^ 4) 0 0 = sourceOperator D m.X m.B := by
  rw [blockCurrent_pow_four, QTDSBlockTrace119.current_pair_eq_UV]
  rfl

theorem swap_RX (m m' : LocalMap A) (hX : m'.X = m.Y) (hY : m'.Y = m.X) : m'.RX = m.RY := by
  calc m'.RX = m'.RX * ((1 + m.Y * m.X) * m.RY) := by rw [m.one_add_YX_mul_RY, mul_one]
    _ = (m'.RX * (1 + m'.X * m'.Y)) * m.RY := by rw [hX, hY, mul_assoc]
    _ = m.RY := by rw [m'.RX_mul_one_add_XY, one_mul]

theorem swap_RY (m m' : LocalMap A) (hX : m'.X = m.Y) (hY : m'.Y = m.X) : m'.RY = m.RX := by
  calc m'.RY = (m.RX * (1 + m.X * m.Y)) * m'.RY := by rw [m.RX_mul_one_add_XY, one_mul]
    _ = m.RX * ((1 + m'.Y * m'.X) * m'.RY) := by rw [hX, hY, mul_assoc]
    _ = m.RX := by rw [m'.one_add_YX_mul_RY, mul_one]

/-- The lower block of `((D Pi) R)^4` is the upper block of the map with `X` and `Y` exchanged. -/
theorem block_lower_swap (m m' : LocalMap A) (D : NCDerivation A) (hX : m'.X = m.Y)
    (hY : m'.Y = m.X) :
    ((QTDSBlockTrace119.blockCurrent m D) ^ 4) 1 1 =
      ((QTDSBlockTrace119.blockCurrent m' D) ^ 4) 0 0 := by
  rw [blockCurrent_pow_four, blockCurrent_pow_four, swap_RX m m' hX hY, swap_RY m m' hX hY, hX, hY]
  rfl

/-- `app:qtds-proof`, "the two diagonal contributions have equal cyclic trace", for any additive
functional `τ` with `τ (a * b) = τ (b * a)` and any 119 local map; hence the `1/48` versus `1/24`
normalisation of `eq:qtds-three-terms` at the level of such a functional. (On the open position
matrices of this component the `Matrix.trace` of these strictly upper triangular blocks is zero, so
this abstract statement is not what the coefficient theorems below use.) -/
theorem trace_blocks_eq {K : Type*} [Field K] [CharZero K] (τ : A →+ K)
    (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (m : LocalMap A) (D : NCDerivation A) :
    τ (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 1 1) =
      τ (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 0 0) ∧
    (1 / 48 : K) * (τ (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 0 0) +
        τ (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 1 1)) =
      (1 / 24 : K) * τ (sourceOperator D m.X m.B) := by
  have hlow : τ (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 1 1) =
      τ (((QTDSBlockTrace119.blockCurrent m D) ^ 4) 0 0) := by
    rw [blockCurrent_pow_four]
    change τ ((D.apply m.Y * m.RX * (D.apply m.X * m.RY)) ^ 2) =
      τ ((D.apply m.X * m.RY * (D.apply m.Y * m.RX)) ^ 2)
    rw [pow_two, pow_two]
    rw [show D.apply m.Y * m.RX * (D.apply m.X * m.RY) * (D.apply m.Y * m.RX * (D.apply m.X * m.RY)) =
        (D.apply m.Y * m.RX) * ((D.apply m.X * m.RY) * (D.apply m.Y * m.RX) * (D.apply m.X * m.RY))
        by noncomm_ring, hτ]
    congr 1
    noncomm_ring
  refine ⟨hlow, ?_⟩
  rw [hlow, ← block_upper]
  ring

/-- Ring identity: the explicit inverse of `1 + (E J)(O J)` for odd `J`. -/
theorem cayley_inverse (E O J R0 : A) (hEO : E + O = 1) (h1 : E * J * E = 0)
    (h2 : E * (J * J) * O = 0) (hR : (1 + J * J) * R0 = 1) :
    (1 + E * J * (O * J)) * (O + E * R0) = 1 := by
  have hO : O = 1 - E := by rw [← hEO]; abel
  have k1 : E * J * O = E * J := by rw [hO, mul_sub, mul_one, h1, sub_zero]
  have k2 : E * (J * J) * E = E * (J * J) := by
    have h := h2
    rw [hO, mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have hxy : E * J * (O * J) = E * (J * J) := by rw [← mul_assoc, k1, mul_assoc]
  calc (1 + E * J * (O * J)) * (O + E * R0)
      = O + E * R0 + E * (J * J) * O + E * (J * J) * E * R0 := by rw [hxy]; noncomm_ring
    _ = O + E * R0 + 0 + E * (J * J) * R0 := by rw [h2, k2]
    _ = O + E * ((1 + J * J) * R0) := by noncomm_ring
    _ = 1 := by rw [hR, mul_one, add_comm, hEO]

/-- Ring identity: `B = Y R_X` is the odd-start projection of `J R0`. -/
theorem block_B_form (E O J R0 : A) (hEO : E + O = 1) (h3 : O * J * O = 0) :
    O * J * (O + E * R0) = O * (J * R0) := by
  have k : O * J * E = O * J := by
    have h := congrArg (fun x => O * J * x) hEO
    simp only [mul_add, mul_one] at h
    rw [h3, add_zero] at h
    exact h
  calc O * J * (O + E * R0) = O * J * O + O * J * E * R0 := by noncomm_ring
    _ = O * (J * R0) := by rw [h3, k, zero_add, mul_assoc]

end

/-! ## 2. The concrete alternating Cayley block map -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

omit [Fintype q] [DecidableEq q] in
theorem startField_eq_zero_of_le (u : List (q → K)) (A : List (q → K) → K) (b : Bool)
    {i j : Fin (u.length + 1)} (h : j.val ≤ i.val) : startField u A b i j = 0 := by
  simp only [startField, tableField, iteF (show ¬ i.val < j.val by omega), ite_self]

omit [Fintype q] [DecidableEq q] in
/-- `1 + X Y` is unipotent upper triangular, hence invertible (no hypothesis). -/
theorem isUnit_one_add_startField_mul (u : List (q → K)) (A C : List (q → K) → K)
    (b b' : Bool) : IsUnit (1 + startField u A b * startField u C b') := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hU : (1 + startField u A b * startField u C b').IsUpperTriangular := by
    intro i j hji
    have hji' : j.val < i.val := hji
    rw [Matrix.add_apply, Matrix.one_apply, iteF (fun h : i = j => by rw [h] at hji'; omega),
      Matrix.mul_apply, zero_add]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : i.val < x.val
    · rw [startField_eq_zero_of_le u C b' (show j.val ≤ x.val by omega), mul_zero]
    · rw [startField_eq_zero_of_le u A b (show x.val ≤ i.val by omega), zero_mul]
  have hd : ∀ i, (1 + startField u A b * startField u C b') i i = 1 := by
    intro i
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_zero, add_zero]
    intro x _
    by_cases hx : i.val < x.val
    · rw [startField_eq_zero_of_le u C b' (show i.val ≤ x.val by omega), mul_zero]
    · rw [startField_eq_zero_of_le u A b (show x.val ≤ i.val by omega), zero_mul]
  rw [Matrix.det_of_isUpperTriangular hU, Finset.prod_eq_one (fun i _ => hd i)]
  exact isUnit_one

/-- **The alternating Cayley block map.** `X` = positive current table on the positions of
polarity `b`, `Y` = the same table on the positions of polarity `!b`; unit `1 + X Y`. -/
noncomputable def cayleyBlockMap (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (u : List (q → K))
    (b : Bool) : LocalMap (Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K) where
  X := startField u (curr G) b
  Y := startField u (curr G) (!b)
  unit := (isUnit_one_add_startField_mul u (curr G) (curr G) b (!b)).unit
  unit_eq := IsUnit.unit_spec _

omit [Fintype q] [DecidableEq q] in
theorem cayleyBlockMap_X (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (u : List (q → K)) (b : Bool) :
    (cayleyBlockMap G u b).X = startField u (curr G) b := rfl

omit [Fintype q] [DecidableEq q] in
theorem cayleyBlockMap_Y (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (u : List (q → K)) (b : Bool) :
    (cayleyBlockMap G u b).Y = startField u (curr G) (!b) := rfl

omit [Fintype q] [DecidableEq q] in
theorem currentMap_Y_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (k : ι → q → K) :
    (currentMap G k).Y = currentSeries G k := rfl

omit [Fintype q] [DecidableEq q] in
/-- `R0 = wordMatrix (R_X of the 129 current map)` is a right inverse of `1 + J J`. -/
theorem one_add_sq_mul_R0 (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (u : List (q → K)) :
    (1 + tableField u (curr G) * tableField u (curr G)) *
      wordMatrix u (List.finRange u.length) (currentMap G u.get).RX = 1 := by
  have hk : (List.finRange u.length).map u.get = u := List.map_get_finRange u
  have hv : (List.finRange u.length).length = u.length := List.length_finRange
  have gJ := graded_currentSeries G u.get
  have gR := QTDSChiralDictionary236.graded_currentMap_RX G u.get
  have h := congrArg (wordMatrix (K := K) u (List.finRange u.length))
    (currentMap G u.get).one_add_XY_mul_RX
  rw [currentMap_X_eq, currentMap_Y_eq] at h
  rw [wordMatrix_mul hv (graded_add QTDSChiralDictionary236.graded_one (graded_mul gJ gJ)) gR,
    wordMatrix_add, wordMatrix_one hv, wordMatrix_mul hv gJ gJ, wordMatrix_currentSeries G hk] at h
  exact h

omit [Fintype q] [DecidableEq q] in
/-- `J R0` is the negative current table (129 `B = J R_X`, 131/237 `wc_currentMap_B`). -/
theorem tableField_mul_R0 (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (u : List (q → K)) :
    tableField u (curr G) * wordMatrix u (List.finRange u.length) (currentMap G u.get).RX =
      tableField u (negCurrent G) := by
  have hk : (List.finRange u.length).map u.get = u := List.map_get_finRange u
  have hv : (List.finRange u.length).length = u.length := List.length_finRange
  have gJ := graded_currentSeries G u.get
  have gR := QTDSChiralDictionary236.graded_currentMap_RX G u.get
  have h : wordMatrix u (List.finRange u.length) (currentMap G u.get).B =
      wordMatrix u (List.finRange u.length) (currentSeries G u.get * (currentMap G u.get).RX) :=
    rfl
  rw [wordMatrix_currentMap_B G hk, wordMatrix_mul hv gJ gR, wordMatrix_currentSeries G hk] at h
  exact h.symm

/-- **The resolvent `R_X = (1 + X Y)^{-1}`** in closed form. -/
theorem cayleyBlockMap_RX (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (u : List (q → K)) (b : Bool) :
    (cayleyBlockMap G u b).RX = parityProj (u.length + 1) (!b) +
      parityProj (u.length + 1) b * wordMatrix u (List.finRange u.length) (currentMap G u.get).RX := by
  have hJ := tableField_oddSupp u (A := curr G) (fun x hx => curr_of_even G hx)
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [(cayleyBlockMap G u b).unit_eq, cayleyBlockMap_X, cayleyBlockMap_Y, startField_eq,
    startField_eq]
  exact cayley_inverse _ _ _ _ (parityProj_add _ b) (oddSupp_proj hJ b)
    (evenSupp_proj (oddSupp_mul_oddSupp hJ hJ) b) (one_add_sq_mul_R0 G u)

/-- **`B = Y (1 + X Y)^{-1}` is the negative current table starting at `!b`** (`eq:qtds-map`). -/
theorem cayleyBlockMap_B (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K) (u : List (q → K)) (b : Bool) :
    (cayleyBlockMap G u b).B = startField u (negCurrent G) (!b) := by
  have hJ := tableField_oddSupp u (A := curr G) (fun x hx => curr_of_even G hx)
  unfold LocalMap.B
  rw [cayleyBlockMap_RX, cayleyBlockMap_Y, startField_eq, startField_eq, ← tableField_mul_R0 G u]
  exact block_B_form _ _ _ _ (parityProj_add _ b) (oddSupp_proj hJ (!b))

theorem cayleyBlock_upper_eq_sourceOperator (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K)
    (u : List (q → K)) (b : Bool)
    (D : NCDerivation (Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K)) :
    ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b) D) ^ 4) 0 0 =
      sourceOperator D (startField u (curr G) b) (startField u (negCurrent G) (!b)) := by
  rw [block_upper, cayleyBlockMap_B]
  rfl

theorem cayleyBlock_lower_eq_sourceOperator (G : (q → K) →ₗ[K] (q → K) →ₗ[K] K)
    (u : List (q → K)) (b : Bool)
    (D : NCDerivation (Matrix (Fin (u.length + 1)) (Fin (u.length + 1)) K)) :
    ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap G u b) D) ^ 4) 1 1 =
      sourceOperator D (startField u (curr G) (!b)) (startField u (negCurrent G) b) := by
  rw [block_lower_swap (cayleyBlockMap G u b) (cayleyBlockMap G u (!b)) D rfl
    (by rw [cayleyBlockMap_Y, cayleyBlockMap_X, Bool.not_not]),
    cayleyBlock_upper_eq_sourceOperator, Bool.not_not]

end

/-! ## 3. The two blocks on the actual source derivation -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Upper block** = parity projection `b` of the word matrix of the 236 unpolarised
coefficient `((D J) R_X)^4` (equivalently the 237 `(U + V)^2`). -/
theorem cayleyBlock_upper (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u) (b : Bool) :
    ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b)
        (sourceDeriv g im (wordPotential u) P)) ^ 4) 0 0 =
      parityProj (u.length + 1) b * wordMatrix u v
        (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P)).apply
          (currentSeries (Matrix.toBilin' g) k) * (currentMap (Matrix.toBilin' g) k).RX) ^ 4) := by
  rw [cayleyBlock_upper_eq_sourceOperator, sourceOperator_polarised g im P u _
    (fun x hx => curr_of_even (Matrix.toBilin' g) hx)
    (fun x hx => negCurrent_of_even (Matrix.toBilin' g) hx) b,
    sourceOperator_eq_wordMatrix g him P hk, QTDSChiralDictionary236.UV_sq_eq_sourceK_pow_four]

/-- **Lower block** = parity projection `!b` of the same word matrix. -/
theorem cayleyBlock_lower (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    {u : List (q → K)} {v : List ι} {k : ι → q → K} (hk : v.map k = u) (b : Bool) :
    ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) u b)
        (sourceDeriv g im (wordPotential u) P)) ^ 4) 1 1 =
      parityProj (u.length + 1) (!b) * wordMatrix u v
        (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (k a) P)).apply
          (currentSeries (Matrix.toBilin' g) k) * (currentMap (Matrix.toBilin' g) k).RX) ^ 4) := by
  have h := sourceOperator_polarised g im P u (wordPotential u)
    (fun x hx => curr_of_even (Matrix.toBilin' g) hx)
    (fun x hx => negCurrent_of_even (Matrix.toBilin' g) hx) (!b)
  rw [Bool.not_not] at h
  rw [cayleyBlock_lower_eq_sourceOperator, h, sourceOperator_eq_wordMatrix g him P hk,
    QTDSChiralDictionary236.UV_sq_eq_sourceK_pow_four]

end

/-! ## 4. Root entries on the open readings and the three normalisations -/

section
variable {K : Type*} [Field K] {q : Type*} [Fintype q] [DecidableEq q]

/-- Root entry of the upper block on the `j`-th open reading, polarity `decide (j % 2 = s)`. -/
noncomputable def cayleyUpperRoot (g : Matrix q q K) (im : K) (P : q → K) (s : ℕ)
    (w : List (q → K)) (j : ℕ) : K :=
  ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) (w.rotate j)
      (decide (j % 2 = s))) (sourceDeriv g im (wordPotential (w.rotate j)) P)) ^ 4) 0 0
    (firstPosition (w.rotate j)) (lastPosition (w.rotate j))

/-- Root entry of the lower block on the `j`-th open reading. -/
noncomputable def cayleyLowerRoot (g : Matrix q q K) (im : K) (P : q → K) (s : ℕ)
    (w : List (q → K)) (j : ℕ) : K :=
  ((QTDSBlockTrace119.blockCurrent (cayleyBlockMap (Matrix.toBilin' g) (w.rotate j)
      (decide (j % 2 = s))) (sourceDeriv g im (wordPotential (w.rotate j)) P)) ^ 4) 1 1
    (firstPosition (w.rotate j)) (lastPosition (w.rotate j))

/-- The upper root entry is the module-1 quartic root entry (no hypothesis). -/
theorem cayleyUpperRoot_eq_quarticRoot (g : Matrix q q K) (im : K) (P : q → K) (s : ℕ)
    (w : List (q → K)) (j : ℕ) :
    cayleyUpperRoot g im P s w j =
      quarticRoot g im P (curr (Matrix.toBilin' g)) (negCurrent (Matrix.toBilin' g)) s w j := by
  unfold cayleyUpperRoot quarticRoot
  rw [cayleyBlock_upper_eq_sourceOperator]

theorem cayleyUpperRoot_eq (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    (s : ℕ) (w : List (q → K)) (j : ℕ) :
    cayleyUpperRoot g im P s w j = if j % 2 = s then
      wc (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P)).apply
        (currentSeries (Matrix.toBilin' g) w.get) * (currentMap (Matrix.toBilin' g) w.get).RX) ^ 4)
          ((List.finRange w.length).rotate j) else 0 := by
  rw [cayleyUpperRoot_eq_quarticRoot, quarticRoot_eq g him P s w j,
    QTDSChiralDictionary236.UV_sq_eq_sourceK_pow_four]

theorem cayleyLowerRoot_eq (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    (s : ℕ) (w : List (q → K)) (j : ℕ) :
    cayleyLowerRoot g im P s w j = if j % 2 = s then 0 else
      wc (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P)).apply
        (currentSeries (Matrix.toBilin' g) w.get) * (currentMap (Matrix.toBilin' g) w.get).RX) ^ 4)
          ((List.finRange w.length).rotate j) := by
  have hk : ((List.finRange w.length).rotate j).map w.get = w.rotate j := by
    rw [List.map_rotate, List.map_get_finRange]
  have h := root_eq g him P hk (!decide (j % 2 = s))
  rw [Bool.not_not] at h
  unfold cayleyLowerRoot
  rw [cayleyBlock_lower_eq_sourceOperator, h, QTDSChiralDictionary236.UV_sq_eq_sourceK_pow_four]
  by_cases hj : j % 2 = s
  · simp [hj]
  · simp [hj]

/-- **Each reading:** upper + lower root entry = the unpolarised 236 coefficient. -/
theorem cayley_block_root_sum (g : Matrix q q K) {im : K} (him : im ^ 2 = -1) (P : q → K)
    (s : ℕ) (w : List (q → K)) (j : ℕ) :
    cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j =
      wc (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P)).apply
        (currentSeries (Matrix.toBilin' g) w.get) * (currentMap (Matrix.toBilin' g) w.get).RX) ^ 4)
          ((List.finRange w.length).rotate j) := by
  rw [cayleyUpperRoot_eq g him P s w j, cayleyLowerRoot_eq g him P s w j]
  by_cases hj : j % 2 = s
  · rw [iteT hj, iteT hj, add_zero]
  · rw [iteF hj, iteF hj, zero_add]

/-- **T2 headline.** `(1/48)` times the rotation sum of upper + lower block root entries, `(1/24)`
times the upper (positive first position) rotation sum, and `(1/24)` times the lower (negative first
position) rotation sum all equal the literal chiral one-source tree sum `eq:alln-action`. Hypotheses:
`im ^ 2 = -1`, `s < 2`. -/
theorem cayley_alt_trace_eq_treeSum [CharZero K] (g : Matrix q q K) {im : K}
    (him : im ^ 2 = -1) (P : q → K) (w : List (q → K)) (s : ℕ) (hs : s < 2) :
    (1 / 48 : K) * ((List.range w.length).map fun j =>
        cayleyUpperRoot g im P s w j + cayleyLowerRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    (1 / 24 : K) * ((List.range w.length).map fun j => cayleyUpperRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w ∧
    (1 / 24 : K) * ((List.range w.length).map fun j => cayleyLowerRoot g im P s w j).sum =
      ChiralAction.treeSum (Matrix.toBilin' g) P w := by
  have hall := QTDSChiralDictionary236.chiral_operator_eq_treeSum (Matrix.toBilin' g) w.get P
    (List.finRange w.length)
  rw [List.length_finRange, List.map_get_finRange] at hall
  have h2 := QTDSQuarticTreeSum237.rotation_sum_eq_two_parity (Matrix.toBilin' g) w.get P
    (List.finRange w.length) (1 - s) (by omega)
  rw [List.length_finRange] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← hall]
    exact congrArg (fun x => (1 / 48 : K) * x) (congrArg List.sum
      (List.map_congr_left fun j _ => cayley_block_root_sum g him P s w j))
  · rw [QTDSQuarticTreeSum237.finite_source_words (Matrix.toBilin' g) P w s hs,
      ← quartic_root_sum_eq_W g him P w s hs]
    exact congrArg (fun x => (1 / 24 : K) * x) (congrArg List.sum
      (List.map_congr_left fun j _ => cayleyUpperRoot_eq_quarticRoot g im P s w j))
  · have hl : ((List.range w.length).map fun j => cayleyLowerRoot g im P s w j) =
        (List.range w.length).map fun j => if j % 2 = 1 - s then
          wc (((seriesDeriv (fun a => 2 * Matrix.toBilin' g (w.get a) P)).apply
            (currentSeries (Matrix.toBilin' g) w.get) *
              (currentMap (Matrix.toBilin' g) w.get).RX) ^ 4)
            ((List.finRange w.length).rotate j) else 0 := by
      refine List.map_congr_left fun j _ => ?_
      rw [cayleyLowerRoot_eq g him P s w j]
      by_cases hj : j % 2 = s
      · rw [iteT hj, iteF (by omega)]
      · rw [iteF hj, iteT (by omega)]
    rw [hl, ← hall, h2]
    ring

end

end YMEYM.QTDSSourceCoefficient272
