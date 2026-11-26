import YMEYM.ActualVectorCutLocal

/-!
# The actual YM edge-channel residue, at arbitrary multiplicity

For `order = w ++ [j,k]`, the proper channel `w` has arbitrary length.
Only the final binary summand has `current w` as a child. Every remaining
current is regular by explicit proper-infix denominators. Thus this is a
complete amplitude residue, not an assumed marked-tree factorization.
The larger amputated root `w ++ [j]` is NOT required to be regular.
-/

set_option autoImplicit false

namespace YMEYM.ActualVectorCutEdge

open Matrix TensorGenerators275 TensorSpecialization281 LocalSpec ActualVectorCutLocal

noncomputable section

variable {A F K σ : Type*} [CommRing A] [Field F] [Field K] [Fintype σ]

/-- Exact domain for this channel: every proper infix of the amputated
root except the selected cut word. It assumes no residue identity. -/
def EdgeReg (G : Matrix σ σ K) (p : Nat → σ → K) (w : List Nat) (j : Nat) : Prop :=
  ∀ u : List Nat, u <:+: w ++ [j] → 2 ≤ u.length → u.length < (w ++ [j]).length →
    u ≠ w → dot G (mom p u) (mom p u) ≠ 0

theorem EdgeReg.numerReg {G : Matrix σ σ K} {p : Nat → σ → K}
    {w : List Nat} {j : Nat} (h : EdgeReg G p w j) : NumerReg G p w := by
  intro u hu h2 hlt
  apply h u (hu.trans (List.prefix_append w [j]).isInfix) h2
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro heq
    subst heq
    omega

theorem EdgeReg.flatReg {G : Matrix σ σ K} {p : Nat → σ → K}
    {w v : List Nat} {j : Nat} (h : EdgeReg G p w j)
    (hv : v <:+: w ++ [j]) (hlen : v.length ≤ w.length) (hne : v ≠ w) :
    FlatReg G p v := by
  intro u hu h2
  have hule := hu.length_le
  apply h u (hu.trans hv) h2
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro heq
    subst u
    apply hne
    exact (hu.eq_of_length (by omega)).symm

theorem splits2_append_singleton {w : List Nat} (hw : w ≠ []) (j : Nat) :
    splits2 (w ++ [j]) =
      ((splits2 w).map fun xy => (xy.1, xy.2 ++ [j])) ++ [(w, [j])] := by
  have hpos := List.length_pos_of_ne_nil hw
  simp only [splits2, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  rw [show w.length = (w.length - 1) + 1 by omega, List.range_succ,
    List.map_append, List.map_singleton, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro n hn
    have hn' : n < w.length - 1 := List.mem_range.mp hn
    simp only [Function.comp_apply]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  · rw [Nat.sub_add_cancel hpos]
    simp

/-- All terms except the selected propagator, written directly from
the actual binary/ternary BG sums. -/
def edgeRemainder (G : Matrix σ σ F) (p e : Nat → σ → F) (w : List Nat) (j : Nat) : σ → F :=
  ((splits2 w).map fun xy => bin G (current G p e xy.1)
    (current G p e (xy.2 ++ [j])) (mom p xy.1) (mom p (xy.2 ++ [j]))).sum
  + ((splits3 (w ++ [j])).map fun xyz =>
    tri G (current G p e xyz.1) (current G p e xyz.2.1) (current G p e xyz.2.2)).sum

theorem numer_edge_decomposition (G : Matrix σ σ F) (p e : Nat → σ → F)
    {w : List Nat} (hw : w ≠ []) (j : Nat) :
    numer G p e (w ++ [j]) =
      bin G (current G p e w) (e j) (mom p w) (p j) + edgeRemainder G p e w j := by
  rw [numer_eq, splits2_append_singleton hw j]
  simp only [List.map_append, List.sum_append, List.map_map,
    List.map_singleton, List.sum_singleton, current_singleton, mom_singleton, edgeRemainder]
  dsimp only [Function.comp_def]
  abel

variable {S : LocalSpec A F K}
  {GF : Matrix σ σ F} {GK : Matrix σ σ K}
  {pF eF : Nat → σ → F} {pK eK : Nat → σ → K}

/-- Every remainder denominator is checked. Freshness is label
freshness only: distinct labels may have coincident physical momenta. -/
theorem edgeRemainder_rel
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List Nat} {j : Nat}
    (hfresh : j ∉ w) (hreg : EdgeReg GK pK w j) :
    S.RelV (edgeRemainder GF pF eF w j) (edgeRemainder GK pK eK w j) := by
  unfold edgeRemainder
  refine (RelV.list_sum _ fun xy hxy => ?_).add (RelV.list_sum _ fun xyz hxyz => ?_)
  · obtain ⟨hx, _hy⟩ := infix_of_mem_splits2 hxy
    obtain ⟨lx, _ly⟩ := length_lt_of_mem_splits2 hxy
    obtain ⟨hcat, _nx, _ny⟩ := mem_splits2.mp hxy
    have hry : xy.2 ++ [j] <:+: w ++ [j] := by
      rw [← hcat, List.append_assoc]
      exact (List.suffix_append _ _).isInfix
    have hlen : (xy.2 ++ [j]).length ≤ w.length := by
      have hl := congrArg List.length hcat
      have hn := List.length_pos_of_ne_nil _nx
      simp only [List.length_append, List.length_singleton] at hl ⊢
      omega
    have hneq : xy.2 ++ [j] ≠ w := by
      intro h
      apply hfresh
      rw [← h]
      simp
    exact relV_bin hG (current_rel hG hp he (hreg.numerReg.flatReg hx lx))
      (current_rel hG hp he (hreg.flatReg hry hlen hneq))
      (relV_mom hp _) (relV_mom hp _)
  · obtain ⟨ix, iy, iz⟩ := infix_of_mem_splits3 hxyz
    obtain ⟨hcat, nx, ny, nz⟩ := mem_splits3.mp hxyz
    have hl := congrArg List.length hcat
    have lx := List.length_pos_of_ne_nil nx
    have ly := List.length_pos_of_ne_nil ny
    have lz := List.length_pos_of_ne_nil nz
    simp only [List.length_append, List.length_singleton] at hl
    have hfx : FlatReg GK pK xyz.1 := hreg.flatReg ix (by omega) (by
      intro h; have := congrArg List.length h; omega)
    have hfy : FlatReg GK pK xyz.2.1 := hreg.flatReg iy (by omega) (by
      intro h; have := congrArg List.length h; omega)
    have hfz : FlatReg GK pK xyz.2.2 := hreg.flatReg iz (by omega) (by
      intro h; have := congrArg List.length h; omega)
    exact relV_tri hG (current_rel hG hp he hfx) (current_rel hG hp he hfy)
      (current_rel hG hp he hfz)

/-- The full actual numerator residue, not only a singled-out summand.
All other summands specialize to zero after scaling by the cut mass. -/
theorem numer_edge_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List Nat} {j : Nat}
    (hw : 2 ≤ w.length) (hfresh : j ∉ w) (hreg : EdgeReg GK pK w j)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0)
    (hcut : dot GK (mom pK w) (mom pK w) = 0) :
    S.RelV (dot GF (mom pF w) (mom pF w) • numer GF pF eF (w ++ [j]))
      (bin GK (numer GK pK eK w) (eK j) (mom pK w) (pK j)) := by
  have hw' : w ≠ [] := by intro h; subst w; simp at hw
  have hD : S.Rel (dot GF (mom pF w) (mom pF w)) 0 := by
    simpa only [hcut] using rel_dot hG (relV_mom hp w) (relV_mom hp w)
  have hlead := relV_bin hG (root_current_cut hG hp he hw hreg.numerReg hden)
    (he j) (relV_mom hp w) (hp j)
  rw [bin_smul_left] at hlead
  rw [numer_edge_decomposition GF pF eF hw' j, smul_add]
  simpa only [zero_smul, add_zero] using
    hlead.add (RelV.smul hD (edgeRemainder_rel hG hp he hfresh hreg))

/-- Complete arbitrary-length edge-channel cut of the actual 275
YM amplitude. This supplies a regular scaled lift in the power-series
instance. No root mass, final BCJ, or residue equality is assumed. -/
theorem ymAmp_edge_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List Nat} {j : Nat}
    (k : Nat) (hw : 2 ≤ w.length) (hfresh : j ∉ w) (hreg : EdgeReg GK pK w j)
    (hden : dot GF (mom pF w) (mom pF w) ≠ 0)
    (hcut : dot GK (mom pK w) (mom pK w) = 0) :
    S.Rel (dot GF (mom pF w) (mom pF w) * ymAmp GF pF eF (w ++ [j, k]))
      (dot GK (bin GK (numer GK pK eK w) (eK j) (mom pK w) (pK j)) (eK k)) := by
  have hr := rel_dot hG (numer_edge_cut hG hp he hw hfresh hreg hden hcut) (he k)
  rw [dot_smul_left] at hr
  rw [show w ++ [j, k] = (w ++ [j]) ++ [k] by simp only [List.append_assoc]; rfl,
    ymAmp, List.dropLast_concat, List.getLastD_concat]
  exact hr

end
end YMEYM.ActualVectorCutEdge
