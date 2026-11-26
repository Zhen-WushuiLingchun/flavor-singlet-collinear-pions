import YMEYM.ActualVectorCutEdge

/-!
# Internal vector contraction and actual lower YM amplitudes

The state sum is the inverse-metric contraction, not an unweighted sum
of Cartesian polarizations. Both lower node labels are assigned opposite
momenta, and the actual left root stays amputated.
-/

set_option autoImplicit false

namespace YMEYM.ActualVectorCutSewing

open Matrix TensorGenerators275 TensorSpecialization281 LocalSpec
  ActualVectorCutLocal ActualVectorCutEdge

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

local instance classicalDecidableEq : DecidableEq σ := Classical.decEq σ

/-- Component states; these are a complete vector basis. Restriction to
physical transverse states needs an additional Ward/completeness bridge. -/
def component (i : σ) : σ → K := by
  classical
  exact Pi.single i 1

/-- The matrix of the propagator contracts the two covectors.
`G * H = 1` fixes `H` as the right inverse metric. -/
def statePair (H : Matrix σ σ K) (L R : σ → K) : K := L ⬝ᵥ (H *ᵥ R)

theorem left_components (G : Matrix σ σ K) (v : σ → K) :
    (fun i => dot G v (component i)) = v ᵥ* G := by
  classical
  ext i
  simp only [dot, component, Matrix.dotProduct_mulVec, dotProduct_single, mul_one]

theorem component_expansion (v : σ → K) : (∑ i, v i • component i) = v := by
  classical
  ext j
  simp [component, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

theorem linearMap_component_expansion (L : (σ → K) →ₗ[K] K) (v : σ → K) :
    L v = v ⬝ᵥ (fun i => L (component i)) := by
  conv_lhs => rw [← component_expansion v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- Exact completeness with the actual metric weights. This proves
the vector contraction instead of introducing it as a cut hypothesis. -/
theorem statePair_linearMap (G H : Matrix σ σ K) (hGH : G * H = 1)
    (v : σ → K) (L : (σ → K) →ₗ[K] K) :
    statePair H (fun i => dot G v (component i)) (fun i => L (component i)) = L v := by
  rw [statePair, left_components, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hGH, Matrix.one_mulVec, linearMap_component_expansion]

/-- The right binary vertex as a genuine linear functional of its
node polarization, in the literal BG normalization. -/
def binaryFunctional (G : Matrix σ σ K) (b pa pb c : σ → K) : (σ → K) →ₗ[K] K where
  toFun a := dot G (bin G a b pa pb) c
  map_add' a a' := by
    simp only [bin, dot_add_left, dot_smul_left, dot_sub_left]
    ring
  map_smul' d a := by
    rw [bin_smul_left, dot_smul_left]
    rfl

omit [Fintype σ] in
/-- Agreement of currents when all momentum/polarization values on
the word agree. This is structural and does not evaluate singular
currents to define any residue. -/
theorem mom_congr_on_word (p p' : Nat → σ → K) {w : List Nat}
    (hp : ∀ i ∈ w, p i = p' i) : mom p w = mom p' w := by
  unfold mom
  congr 1
  exact List.map_congr_left hp

theorem currentFuel_congr_on_word (G : Matrix σ σ K) (p p' e e' : Nat → σ → K)
    (n : Nat) (w : List Nat) (hp : ∀ i ∈ w, p i = p' i) (he : ∀ i ∈ w, e i = e' i) :
    currentFuel G p e n w = currentFuel G p' e' n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [currentFuel, currentFuel]
    split_ifs with hlen
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact he i (by simp)
    · rw [mom_congr_on_word p p' hp]
      congr 1
      unfold numerWith
      congr 1
      · congr 1
        apply List.map_congr_left
        intro xy hxy
        obtain ⟨hx, hy⟩ := infix_of_mem_splits2 hxy
        rw [ih xy.1 (fun i hi => hp i (hx.sublist.subset hi))
            (fun i hi => he i (hx.sublist.subset hi)),
          ih xy.2 (fun i hi => hp i (hy.sublist.subset hi))
            (fun i hi => he i (hy.sublist.subset hi)),
          mom_congr_on_word p p' (fun i hi => hp i (hx.sublist.subset hi)),
          mom_congr_on_word p p' (fun i hi => hp i (hy.sublist.subset hi))]
      · congr 1
        apply List.map_congr_left
        intro xyz hxyz
        obtain ⟨hx, hy, hz⟩ := infix_of_mem_splits3 hxyz
        rw [ih xyz.1 (fun i hi => hp i (hx.sublist.subset hi))
            (fun i hi => he i (hx.sublist.subset hi)),
          ih xyz.2.1 (fun i hi => hp i (hy.sublist.subset hi))
            (fun i hi => he i (hy.sublist.subset hi)),
          ih xyz.2.2 (fun i hi => hp i (hz.sublist.subset hi))
            (fun i hi => he i (hz.sublist.subset hi))]

theorem current_congr_on_word (G : Matrix σ σ K) (p p' e e' : Nat → σ → K)
    (w : List Nat) (hp : ∀ i ∈ w, p i = p' i) (he : ∀ i ∈ w, e i = e' i) :
    current G p e w = current G p' e' w :=
  currentFuel_congr_on_word G p p' e e' w.length w hp he

theorem numer_congr_on_word (G : Matrix σ σ K) (p p' e e' : Nat → σ → K)
    (w : List Nat) (hp : ∀ i ∈ w, p i = p' i) (he : ∀ i ∈ w, e i = e' i) :
    numer G p e w = numer G p' e' w := by
  rw [numer_eq, numer_eq]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro xy hxy
    obtain ⟨hx, hy⟩ := infix_of_mem_splits2 hxy
    rw [current_congr_on_word G p p' e e' xy.1 (fun i hi => hp i (hx.sublist.subset hi))
        (fun i hi => he i (hx.sublist.subset hi)),
      current_congr_on_word G p p' e e' xy.2 (fun i hi => hp i (hy.sublist.subset hi))
        (fun i hi => he i (hy.sublist.subset hi)),
      mom_congr_on_word p p' (fun i hi => hp i (hx.sublist.subset hi)),
      mom_congr_on_word p p' (fun i hi => hp i (hy.sublist.subset hi))]
  · congr 1
    apply List.map_congr_left
    intro xyz hxyz
    obtain ⟨hx, hy, hz⟩ := infix_of_mem_splits3 hxyz
    rw [current_congr_on_word G p p' e e' xyz.1 (fun i hi => hp i (hx.sublist.subset hi))
        (fun i hi => he i (hx.sublist.subset hi)),
      current_congr_on_word G p p' e e' xyz.2.1 (fun i hi => hp i (hy.sublist.subset hi))
        (fun i hi => he i (hy.sublist.subset hi)),
      current_congr_on_word G p p' e e' xyz.2.2 (fun i hi => hp i (hz.sublist.subset hi))
        (fun i hi => he i (hz.sublist.subset hi))]

/-- Actual lower YM amplitude with outgoing node momentum `-K_w`.
The node is the last/amputated leg, not another BG denominator. -/
def leftYM (G : Matrix σ σ K) (p e : Nat → σ → K)
    (w : List Nat) (node : Nat) (v : σ → K) : K :=
  ymAmp G (Function.update p node (-mom p w)) (Function.update e node v) (w ++ [node])

theorem leftYM_eq (G : Matrix σ σ K) (p e : Nat → σ → K)
    {w : List Nat} {node : Nat} (hnode : node ∉ w) (v : σ → K) :
    leftYM G p e w node v = dot G (numer G p e w) v := by
  unfold leftYM ymAmp
  rw [List.dropLast_concat, List.getLastD_concat, Function.update_self]
  congr 1
  apply numer_congr_on_word
  all_goals
    intro i hi
    have hn : i ≠ node := by intro hn; subst i; exact hnode hi
    exact Function.update_of_ne hn _ _

/-- Actual right three-point YM amplitude: the node momentum is `+K_w`
and the node is FIRST, keeping the literal order at the right root. -/
def rightYM3 (G : Matrix σ σ K) (p e : Nat → σ → K)
    (w : List Nat) (node j k : Nat) (v : σ → K) : K :=
  ymAmp G (Function.update p node (mom p w)) (Function.update e node v) [node, j, k]

theorem rightYM3_eq (G : Matrix σ σ K) (p e : Nat → σ → K)
    (w : List Nat) {node j k : Nat} (hj : j ≠ node) (hk : k ≠ node) (v : σ → K) :
    rightYM3 G p e w node j k v = binaryFunctional G (e j) (mom p w) (p j) (e k) v := by
  change dot G (numer G (Function.update p node (mom p w))
    (Function.update e node v) [node, j]) ((Function.update e node v) k) = _
  rw [numer_pair]
  simp only [Function.update_self, Function.update_of_ne hj, Function.update_of_ne hk,
    binaryFunctional, LinearMap.coe_mk, AddHom.coe_mk]

variable {A F : Type*} [CommRing A] [Field F]
  {S : LocalSpec A F K} {GF : Matrix σ σ F} {GK : Matrix σ σ K}
  {pF eF : Nat → σ → F} {pK eK : Nat → σ → K}

/-- Full actual YM factorization for an arbitrary-length edge channel.
This is derived from the literal recursion, with both actual lower
amplitudes and the inverse-metric state contraction fixed explicitly. -/
theorem ymAmp_edge_factorization
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List Nat} {j : Nat} (k : Nat)
    (hw : 2 ≤ w.length) (hfresh : j ∉ w) (hreg : EdgeReg GK pK w j)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0)
    (hcut : dot GK (mom pK w) (mom pK w) = 0)
    (H : Matrix σ σ K) (hGH : GK * H = 1) (node : Nat)
    (hn : node ∉ w) (hj : j ≠ node) (hk : k ≠ node) :
    S.Rel (dot GF (mom pF w) (mom pF w) * ymAmp GF pF eF (w ++ [j, k]))
      (statePair H (fun i => leftYM GK pK eK w node (component i))
        (fun i => rightYM3 GK pK eK w node j k (component i))) := by
  simp_rw [leftYM_eq GK pK eK hn, rightYM3_eq GK pK eK w hj hk]
  rw [statePair_linearMap GK H hGH]
  exact ymAmp_edge_cut hG hp he k hw hfresh hreg hden hcut

/-- The same COMPLETE actual factorization with a genuine power-series
lift. The generic root mass is nonzero, while its special value is zero.
If it is a simple local parameter, this states an at-most-simple pole
and its precise scaled-cut endpoint. -/
theorem ymAmp_edge_factorization_specializes
    {G : Matrix σ σ (LaurentSeries K)} {G0 : Matrix σ σ K}
    {p e : Nat → σ → LaurentSeries K} {p0 e0 : Nat → σ → K}
    (hG : ∀ i j, CayleySoftRegular.Specializes (G i j) (G0 i j))
    (hp : ∀ i s, CayleySoftRegular.Specializes (p i s) (p0 i s))
    (he : ∀ i s, CayleySoftRegular.Specializes (e i s) (e0 i s))
    {w : List Nat} {j : Nat} (k : Nat)
    (hw : 2 ≤ w.length) (hfresh : j ∉ w) (hreg : EdgeReg G0 p0 w j)
    (hden : dot G (mom p w) (mom p w) ≠ 0)
    (hcut : dot G0 (mom p0 w) (mom p0 w) = 0)
    (H : Matrix σ σ K) (hGH : G0 * H = 1) (node : Nat)
    (hn : node ∉ w) (hj : j ≠ node) (hk : k ≠ node) :
    CayleySoftRegular.Specializes
      (dot G (mom p w) (mom p w) * ymAmp G p e (w ++ [j, k]))
      (statePair H (fun i => leftYM G0 p0 e0 w node (component i))
        (fun i => rightYM3 G0 p0 e0 w node j k (component i))) := by
  exact ymAmp_edge_factorization (S := powerSeriesSpec) hG hp he k hw hfresh
    hreg hden hcut H hGH node hn hj hk

end
end YMEYM.ActualVectorCutSewing
