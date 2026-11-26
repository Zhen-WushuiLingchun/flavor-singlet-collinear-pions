/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-carrier-field-cut-283-20261002/ActualF4CarrierField283.lean`.
Original SHA-256 `05ea918d1ee05c1d3c299028a9494d111ebb86a2c9054969979f6dcde0c6e09c`. -/
import YMEYM.ActualVectorCutCollapsed

/-!
# Actual F4 carrier field cut (task CF, module 1)

Let `I = head :: tail` be a contiguous block of a word `U` with distinct labels, and let `node ∉ U`.
For the literal component-275 field strength
`field U = (K_U ∧ J_U - Σ_{U = x y} J_x ∧ J_y) * G` this module proves that the scaled field
`D_I • field U` (with `D_I = dot G (mom I) (mom I)`) specializes to the literal field strength of the
contracted word `contract head tail node U`, evaluated on the cut data `cutMom` (node momentum `mom I`)
and `cutPol` (node polarization `numer I`).

* `current_cut_block`: the scaled current of `U` itself (both `U = I` and `I` a proper block of `U`).
* `wedge_partition_cut`, `field_correction_cut`: the nonlinear correction is kept.  Splittings keeping
  `I` inside one child are reindexed to the splittings of the contracted word; splittings through `I`
  have regular children, so their scaled endpoint is zero.
* `field_cut`: the scaled field statement.

Domain `FieldCutReg GK pK I U`: every infix `v` of `U` with `2 ≤ v.length` and `v ≠ I` has nonzero
special mass.  This includes `U` itself unless `U = I`; nothing is assumed about the complement of `U`
or about a larger external word.  No symmetry of the metric, null or transverse state, Ward identity,
BCJ relation or factorization is assumed.  The generic mass `D_I` is nonzero, its special value is zero.
-/

set_option autoImplicit false

namespace YMEYM.ActualF4CarrierField283

open Matrix TensorGenerators275 TensorSpecialization281 LocalSpec
  ActualVectorCutLocal ActualVectorCutSewing ActualVectorCutCollapsed ActualVectorCutCollapsedWords

noncomputable section

variable {A F K σ : Type*} [CommRing A] [Field F] [Field K] [Fintype σ]

/-- Exact special-side denominator domain of the scaled field of `U` at the cut `I`: every infix of
`U` of length at least two other than `I` itself (including `U` when `U ≠ I`). -/
def FieldCutReg (G : Matrix σ σ K) (p : Nat → σ → K) (I U : List Nat) : Prop :=
  ∀ v : List Nat, v <:+: U → 2 ≤ v.length → v ≠ I → dot G (mom p v) (mom p v) ≠ 0

theorem FieldCutReg.cutReg {G : Matrix σ σ K} {p : Nat → σ → K} {I U : List Nat}
    (h : FieldCutReg G p I U) : CutReg G p I U :=
  fun v hv h2 _ hne => h v hv h2 hne

theorem FieldCutReg.infix {G : Matrix σ σ K} {p : Nat → σ → K} {I U V : List Nat}
    (h : FieldCutReg G p I U) (hv : V <:+: U) : FieldCutReg G p I V :=
  fun v hvt h2 hne => h v (hvt.trans hv) h2 hne

theorem FieldCutReg.flatReg {G : Matrix σ σ K} {p : Nat → σ → K} {I U : List Nat}
    (h : FieldCutReg G p I U) (hi : ¬ I <:+: U) : FlatReg G p U := by
  intro v hv h2
  apply h v hv h2
  intro heq
  subst v
  exact hi hv

omit [Fintype σ] in
theorem wedge_smul_left (c : K) (a b : σ → K) : wedge (c • a) b = c • wedge a b := by
  ext i j
  simp only [wedge, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- The literal field depends only on the data of the letters of the word. -/
theorem field_congr_on_word (G : Matrix σ σ K) (p p' e e' : Nat → σ → K) (w : List Nat)
    (hp : ∀ i ∈ w, p i = p' i) (he : ∀ i ∈ w, e i = e' i) :
    field G p e w = field G p' e' w := by
  have hsum : ((splits2 w).map fun xy => wedge (current G p e xy.1) (current G p e xy.2)) =
      ((splits2 w).map fun xy => wedge (current G p' e' xy.1) (current G p' e' xy.2)) := by
    apply List.map_congr_left
    intro xy hxy
    obtain ⟨hx, hy⟩ := infix_of_mem_splits2 hxy
    rw [current_congr_on_word G p p' e e' xy.1 (fun i hi => hp i (hx.sublist.subset hi))
        (fun i hi => he i (hx.sublist.subset hi)),
      current_congr_on_word G p p' e e' xy.2 (fun i hi => hp i (hy.sublist.subset hi))
        (fun i hi => he i (hy.sublist.subset hi))]
  rw [field_eq G p e w, field_eq G p' e' w, fieldRaw_eq G p e w, fieldRaw_eq G p' e' w,
    mom_congr_on_word p p' hp, current_congr_on_word G p p' e e' w hp he, hsum]

/-- A word not containing the node has the same field before and after attaching the cut data. -/
theorem field_cut_data_congr (G : Matrix σ σ K) (p e : Nat → σ → K) (I : List Nat) {node : Nat}
    {w : List Nat} (hn : node ∉ w) :
    field G (cutMom p I node) (cutPol G p e I node) w = field G p e w := by
  apply field_congr_on_word
  all_goals
    intro a ha
    have han : a ≠ node := by intro heq; subst a; exact hn ha
    exact Function.update_of_ne han _ _

variable {S : LocalSpec A F K} {GF : Matrix σ σ F} {GK : Matrix σ σ K}
  {pF eF : Nat → σ → F} {pK eK : Nat → σ → K}

/-- The scaled current of the evaluated word `U` itself.  For `U = I` it is the root numerator
(the new node polarization); for `U ⊋ I` only the explicit nonzero mass of `U` is divided. -/
theorem current_cut_block
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail U : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hd : U.Nodup) (hn : node ∉ U) (hi : head :: tail <:+: U)
    (hr : FieldCutReg GK pK (head :: tail) U) :
    S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • current GF pF eF U)
      (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (contract head tail node U)) := by
  by_cases heq : U = head :: tail
  · subst U
    have hroot := root_current_cut hG hp he hI (hr.cutReg.numerReg_cut (List.infix_refl _)) hden
    have hc := contract_cut head node tail (List.nodup_cons.mp hd).1
    simpa only [hc, current_singleton, cutPol, Function.update_self] using hroot
  · exact scaled_current_of_scaled_numer hG hp hd hn hi hI heq
      (hr U (List.infix_refl _) (le_trans hI hi.length_le) heq)
      (numer_cut hG hp he hI hden hcut hd hn hi hr.cutReg)

/-- One actual two-current correction term of `field U`: keeping `I` inside a child gives the
contracted correction term; splitting through `I` gives zero scaled endpoint. -/
theorem wedge_partition_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail U : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hd : U.Nodup) (hn : node ∉ U) (hi : head :: tail <:+: U)
    (hr : CutReg GK pK (head :: tail) U)
    {xy : List Nat × List Nat} (hs : xy ∈ splits2 U) :
    S.RelM (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) •
      wedge (current GF pF eF xy.1) (current GF pF eF xy.2))
      (if Good2 (head :: tail) xy then
        wedge
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
            (contract head tail node xy.1))
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
            (contract head tail node xy.2)) else 0) := by
  obtain ⟨ix, iy⟩ := infix_of_mem_splits2 hs
  obtain ⟨lx, ly⟩ := length_lt_of_mem_splits2 hs
  obtain ⟨hcat, _, _⟩ := mem_splits2.mp hs
  have hdis := (List.nodup_append'.mp (show (xy.1 ++ xy.2).Nodup by rwa [hcat])).2.2
  have hnx : node ∉ xy.1 := fun h => hn (ix.sublist.subset h)
  have hny : node ∉ xy.2 := fun h => hn (iy.sublist.subset h)
  by_cases hg : Good2 (head :: tail) xy
  · rw [ite_eq_left hg]
    rcases hg with hix | hiy
    · have hout := outside_of_disjoint_cut hdis hix
      have hry := current_rel hG hp he (hr.flatReg_uncut iy ly (not_cut_infix_of_outside hout))
      rw [← current_contract_outside GK pK eK head node tail hout hny] at hry
      have hv := relM_wedge
        (current_cut_infix hG hp he hI hden hcut hd hn hi hr ix lx hix) hry
      rw [wedge_smul_left] at hv
      exact hv
    · have hout := outside_of_disjoint_cut hdis.symm hiy
      have hrx := current_rel hG hp he (hr.flatReg_uncut ix lx (not_cut_infix_of_outside hout))
      rw [← current_contract_outside GK pK eK head node tail hout hnx] at hrx
      have hv := relM_wedge hrx
        (current_cut_infix hG hp he hI hden hcut hd hn hi hr iy ly hiy)
      rw [wedge_smul_right] at hv
      exact hv
  · rw [ite_eq_right hg]
    have hv := relM_wedge
      (current_rel hG hp he (hr.flatReg_uncut ix lx (fun h => hg (Or.inl h))))
      (current_rel hG hp he (hr.flatReg_uncut iy ly (fun h => hg (Or.inr h))))
    have hD : S.Rel (dot GF (mom pF (head :: tail)) (mom pF (head :: tail))) 0 := by
      simpa only [hcut] using rel_dot hG (relV_mom hp (head :: tail)) (relV_mom hp (head :: tail))
    simpa only [zero_smul] using RelM.smul hD hv

theorem field_correction_finset (G : Matrix σ σ K) (p e : Nat → σ → K) (U : List Nat) :
    ((splits2 U).map fun xy => wedge (current G p e xy.1) (current G p e xy.2)).sum =
      ∑ xy ∈ (splits2 U).toFinset, wedge (current G p e xy.1) (current G p e xy.2) :=
  (List.sum_toFinset _ (splits2_nodup U)).symm

/-- The complete nonlinear correction of `field U`, scaled by `D_I`, is the correction of the
contracted word on the cut data.  Every actual splitting is accounted for. -/
theorem field_correction_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail U : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hd : U.Nodup) (hn : node ∉ U) (hi : head :: tail <:+: U)
    (hr : CutReg GK pK (head :: tail) U) :
    S.RelM
      (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) •
        ((splits2 U).map fun xy => wedge (current GF pF eF xy.1) (current GF pF eF xy.2)).sum)
      (((splits2 (contract head tail node U)).map fun xy =>
        wedge
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node) xy.1)
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
            xy.2)).sum) := by
  let f := fun (xy : List Nat × List Nat) => wedge
    (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node) xy.1)
    (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node) xy.2)
  have hsum := RelM.finset_sum (splits2 U).toFinset
    (fun xy hxy => wedge_partition_cut hG hp he hI hden hcut hd hn hi hr (List.mem_toFinset.mp hxy))
  change S.RelM
    (∑ xy ∈ (splits2 U).toFinset,
      dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) •
        wedge (current GF pF eF xy.1) (current GF pF eF xy.2))
    (∑ xy ∈ (splits2 U).toFinset,
      if Good2 (head :: tail) xy then
        f (contract head tail node xy.1, contract head tail node xy.2) else 0) at hsum
  rw [← Finset.smul_sum, ← Finset.sum_filter, sum_good2_contract hd hn hi f] at hsum
  rw [field_correction_finset GF pF eF U,
    field_correction_finset GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
      (contract head tail node U)]
  exact hsum

/-- **Scaled field cut.**  The scaled literal field of `U` specializes to the literal field of the
contracted word, with node momentum `mom I` and node polarization `numer I`; the nonlinear correction
is retained, the original matrix orientation `fieldRaw * G` is kept on both sides. -/
theorem field_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail U : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hd : U.Nodup) (hn : node ∉ U) (hi : head :: tail <:+: U)
    (hr : FieldCutReg GK pK (head :: tail) U) :
    S.RelM (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • field GF pF eF U)
      (field GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (contract head tail node U)) := by
  have hJ := current_cut_block hG hp he hI hden hcut hd hn hi hr
  have hc := field_correction_cut hG hp he hI hden hcut hd hn hi hr.cutReg
  have hex := (contract_of_infix hd hn hi).1
  have hm : S.RelV (mom pF U) (mom (cutMom pK (head :: tail) node) (contract head tail node U)) := by
    rw [mom_contract pK hex]
    exact relV_mom hp U
  have hv := ((relM_wedge hm hJ).sub hc).mul hG
  rw [field_eq GF pF eF U, fieldRaw_eq GF pF eF U, ← Matrix.smul_mul, smul_sub, ← wedge_smul_right,
    field_eq GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
      (contract head tail node U),
    fieldRaw_eq GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
      (contract head tail node U)]
  exact hv

/-- Endpoint value at `U = I`: the contracted word is the single node, whose field is
`wedge (mom I) (numer I) * G`. -/
theorem field_cut_root
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hd : (head :: tail).Nodup) (hn : node ∉ head :: tail)
    (hr : FieldCutReg GK pK (head :: tail) (head :: tail)) :
    S.RelM (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • field GF pF eF (head :: tail))
      (wedge (mom pK (head :: tail)) (numer GK pK eK (head :: tail)) * GK) := by
  have h := field_cut hG hp he hI hden hcut hd hn (List.infix_refl _) hr (node := node)
  rwa [contract_cut head node tail (List.nodup_cons.mp hd).1, field_singleton, cutMom, cutPol,
    Function.update_self, Function.update_self] at h

end
end YMEYM.ActualF4CarrierField283
