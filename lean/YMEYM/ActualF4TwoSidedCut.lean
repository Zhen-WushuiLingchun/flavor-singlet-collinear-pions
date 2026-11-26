/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-two-sided-cut-20261003/ActualF4TwoSidedCut.lean`.
Original SHA-256 `2326e5888b56928c1cb2e31497bf57b7b42a2144b904293fec4f127e1e2351dd`. -/
import YMEYM.ActualF4CarrierContribution283

/-!
# Two-sided cut of the literal one-F4 amplitude at an interval channel (task TS, module 1)

Let `I` and `J` be words with `(I ++ J).Nodup`, `2 ≤ |I|`, `2 ≤ |J|`, and a fresh label `node ∉ I ++ J`.
The literal component-275 amplitude `f4Amp (I ++ J)` is the sum of `t8F (blockFields bs) / 4` over the literal
list `fourBlockings (I ++ J)`.  This module splits that list, with multiplicity, into three classes:

* **A** `carrierBlockings I J` (accepted): some block contains `I` as a linear infix;
* **B** `complBlockings I J`: some block contains the complementary word `J` as a linear infix;
* **C** `regularBlockings I J`: neither.

`blockings_three_perm` states that the concatenation of the three filtered lists is a permutation of the literal
list (A and B never hold together, by the accepted `carrier_infix_ne_compl`), and `f4Amp_three_classes` is the
resulting identity of sums.  Class B is the accepted carrier class of `J` in the word `J ++ I`
(`complBlockings_perm`: the four-blockings of `I ++ J` and of `J ++ I` are the same list up to order, since the
two words are rotations of each other).

Scaled by `D_I = dot G (mom I) (mom I)` and specialized to `D_I = 0` (with the accepted `LocalSpec` relation):

* class A gives the accepted carrier contribution `f4Amp (node :: J)` (node momentum `mom I`, node polarization
  `numer I`), `carrier_class_cut`;
* class B gives, under momentum conservation on both sides (so `D_J = D_I` generically and `D_J = 0` at the
  special point), `f4Amp (node :: I)` with node momentum `mom J` and node polarization `numer J`,
  `compl_class_cut`;
* class C has only regular blocks (no block infix equals `I` or `J`), so its scaled endpoint is `0`,
  `regular_class_cut`.

`f4Amp_two_sided_cut` assembles the three.  The single regularity hypothesis is the accepted `CycCutReg`
(all cyclic channels of the F4 range except `I` and `J`), which is symmetric in `I` and `J` (`cycCutReg_symm`).
No cut, class vanishing, symmetry or Ward identity of `f4Amp`, or factorization is a hypothesis.  This is a
cleared-denominator endpoint statement, not a residue reading.
-/

set_option autoImplicit false

namespace YMEYM.ActualF4TwoSidedCut

open Matrix TensorGenerators275 TensorSpecialization281 LocalSpec
  ActualVectorCutCollapsed ActualF4PartitionCollapse283 ActualF4CarrierField283
  ActualF4CarrierContribution283

noncomputable section

/-! ## The three classes of the literal block list -/

/-- Class B: the literal four-blockings of `I ++ J` with a block containing the complementary word `J` as a
linear infix (the test of the accepted `carrierBlockings`, applied to `J`). -/
def complBlockings (I J : List ℕ) : List (List (List ℕ)) :=
  (fourBlockings (I ++ J)).filter (fun bs => decide (∃ slot : Fin 4, J <:+: blockAt bs slot))

/-- Class C: the literal four-blockings of `I ++ J` in which no block contains `I` or `J` as a linear infix. -/
def regularBlockings (I J : List ℕ) : List (List (List ℕ)) :=
  (fourBlockings (I ++ J)).filter (fun bs =>
    !decide (∃ slot : Fin 4, I <:+: blockAt bs slot) && !decide (∃ slot : Fin 4, J <:+: blockAt bs slot))

theorem mem_complBlockings {I J : List ℕ} {bs : List (List ℕ)} :
    bs ∈ complBlockings I J ↔ bs ∈ fourBlockings (I ++ J) ∧ carrier J bs := by
  simp [complBlockings, carrier]

theorem mem_regularBlockings {I J : List ℕ} {bs : List (List ℕ)} :
    bs ∈ regularBlockings I J ↔ bs ∈ fourBlockings (I ++ J) ∧ ¬ carrier I bs ∧ ¬ carrier J bs := by
  simp [regularBlockings, carrier]

/-- A list splits, with multiplicity, along two Boolean tests that never hold together. -/
theorem filter_three_perm {α : Type*} (L : List α) (a b : α → Bool)
    (hab : ∀ x ∈ L, a x = true → b x = false) :
    (L.filter a ++ L.filter b ++ L.filter (fun x => !a x && !b x)).Perm L := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih' := ih fun y hy => hab y (List.mem_cons_of_mem x hy)
    have hx := hab x List.mem_cons_self
    cases ha : a x <;> cases hb : b x
    · simp only [List.filter_cons, ha, hb, Bool.not_false, Bool.and_self, Bool.false_eq_true,
        ↓reduceIte]
      exact List.perm_middle.trans (ih'.cons x)
    · simp only [List.filter_cons, ha, hb, Bool.not_false, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [List.append_assoc, List.cons_append]
      refine List.perm_middle.trans ?_
      rw [← List.append_assoc]
      exact ih'.cons x
    · simp only [List.filter_cons, ha, hb, Bool.not_false, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih'.cons x
    · exact absurd (hx ha) (by simp [hb])

/-- **Exact three-class decomposition with multiplicity.**  The three class lists together are a permutation of
the literal list `fourBlockings (I ++ J)`. -/
theorem blockings_three_perm {I J : List ℕ} (hn : (I ++ J).Nodup) :
    (carrierBlockings I J ++ complBlockings I J ++ regularBlockings I J).Perm (fourBlockings (I ++ J)) := by
  unfold carrierBlockings complBlockings regularBlockings
  refine filter_three_perm _ (fun bs => decide (∃ slot : Fin 4, I <:+: blockAt bs slot))
    (fun bs => decide (∃ slot : Fin 4, J <:+: blockAt bs slot)) fun bs hbs hA => ?_
  apply decide_eq_false
  rintro ⟨slot, hslot⟩
  exact carrier_infix_ne_compl hn (List.mem_filter.2 ⟨hbs, hA⟩) slot hslot rfl

/-- The literal amplitude is the sum of the three class sums (original `/ 4`, no term dropped). -/
theorem f4Amp_three_classes {K σ : Type*} [Field K] [Fintype σ] (G : Matrix σ σ K) (p e : ℕ → σ → K)
    {I J : List ℕ} (hn : (I ++ J).Nodup) :
    f4Amp G p e (I ++ J) =
      ((carrierBlockings I J).map fun bs => t8F (blockFields G p e bs) / 4).sum +
        ((complBlockings I J).map fun bs => t8F (blockFields G p e bs) / 4).sum +
        ((regularBlockings I J).map fun bs => t8F (blockFields G p e bs) / 4).sum := by
  rw [f4Amp, ← ((blockings_three_perm hn).map fun bs => t8F (blockFields G p e bs) / 4).sum_eq,
    List.map_append, List.map_append, List.sum_append, List.sum_append]

/-! ## Class B is the carrier class of `J` in `J ++ I` -/

theorem mem_rotations_append_comm {I J v : List ℕ} :
    v ∈ rotations (I ++ J) ↔ v ∈ rotations (J ++ I) := by
  by_cases hne : I ++ J = []
  · have hne' : J ++ I = [] := by
      rw [List.append_eq_nil_iff] at hne ⊢
      exact ⟨hne.2, hne.1⟩
    rw [hne, hne']
  · have hne' : J ++ I ≠ [] := by
      intro h
      apply hne
      rw [List.append_eq_nil_iff] at h ⊢
      exact ⟨h.2, h.1⟩
    rw [mem_rotations_iff hne, mem_rotations_iff hne']
    exact ⟨fun h => List.isRotated_append.trans h, fun h => List.isRotated_append.trans h⟩

/-- The literal four-blockings of `I ++ J` and of `J ++ I` coincide up to order. -/
theorem fourBlockings_append_comm_perm {I J : List ℕ} (hn : (I ++ J).Nodup) :
    (fourBlockings (I ++ J)).Perm (fourBlockings (J ++ I)) := by
  have hn' : (J ++ I).Nodup := List.nodup_append_comm.1 hn
  refine (List.perm_ext_iff_of_nodup (fourBlockings_nodup hn) (fourBlockings_nodup hn')).2 fun bs => ?_
  rw [mem_fourBlockings_iff, mem_fourBlockings_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, List.isRotated_append.trans h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, List.isRotated_append.trans h3⟩

/-- Class B of `(I, J)` is, up to order, the accepted carrier class of `(J, I)`. -/
theorem complBlockings_perm {I J : List ℕ} (hn : (I ++ J).Nodup) :
    (complBlockings I J).Perm (carrierBlockings J I) :=
  (fourBlockings_append_comm_perm hn).filter _

theorem compl_class_sum {M : Type*} [AddCommMonoid M] (f : List (List ℕ) → M) {I J : List ℕ}
    (hn : (I ++ J).Nodup) :
    ((complBlockings I J).map f).sum = ((carrierBlockings J I).map f).sum :=
  ((complBlockings_perm hn).map f).sum_eq

/-! ## Elementary facts on the two channels -/

/-- Under momentum conservation the complementary channel has the same mass (no symmetry of the metric is used). -/
theorem compl_mass_eq {K σ : Type*} [Field K] [Fintype σ] (G : Matrix σ σ K) (p : ℕ → σ → K)
    {I J : List ℕ} (hcons : mom p (I ++ J) = 0) :
    dot G (mom p J) (mom p J) = dot G (mom p I) (mom p I) := by
  rw [mom_append] at hcons
  rw [eq_neg_of_add_eq_zero_right hcons, dot_neg_left, dot_neg_right, neg_neg]

/-- The accepted cyclic domain `CycCutReg` is symmetric in the two channels. -/
theorem cycCutReg_symm {K σ : Type*} [Field K] [Fintype σ] {G : Matrix σ σ K} {p : ℕ → σ → K}
    {I J : List ℕ} (h : CycCutReg G p I J) : CycCutReg G p J I := by
  intro u ⟨v, hv, huv⟩ h2 hl hJ hI
  refine h u ⟨v, mem_rotations_append_comm.2 hv, huv⟩ h2 ?_ hI hJ
  rw [List.length_append] at hl ⊢
  omega

variable {A F K σ : Type*} [CommRing A] [Field F] [Field K] [Fintype σ]
  {S : LocalSpec A F K} {GF : Matrix σ σ F} {GK : Matrix σ σ K}
  {pF eF : ℕ → σ → F} {pK eK : ℕ → σ → K}

/-! ## The three scaled class endpoints -/

/-- **Class A** (accepted carrier contribution, stated for a general word `I` of length at least two). -/
theorem carrier_class_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {I J : List ℕ} {node : ℕ}
    (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length)
    (hden : dot GF (mom pF I) (mom pF I) ≠ 0)
    (hcut : dot GK (mom pK I) (mom pK I) = 0)
    (h4 : (4 : K) ≠ 0) (hn : (I ++ J).Nodup) (hnode : node ∉ I ++ J)
    (hreg : CycCutReg GK pK I J) :
    S.Rel (dot GF (mom pF I) (mom pF I) *
        ((carrierBlockings I J).map fun bs => t8F (blockFields GF pF eF bs) / 4).sum)
      (f4Amp GK (cutMom pK I node) (cutPol GK pK eK I node) (node :: J)) := by
  obtain ⟨head, tail, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_two_le hI)
  exact carrier_contribution_cut_of_cyc hG hp he hI hJ hden hcut h4 hn hnode hreg

/-- **Class B.**  The scaled class-B sum specializes to the lower amplitude `f4Amp (node :: I)` with node
momentum `mom J` and node polarization `numer J`.  Momentum conservation on the generic side makes `D_J = D_I`;
on the special side it gives `D_J = 0`. -/
theorem compl_class_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {I J : List ℕ} {node : ℕ}
    (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length)
    (hden : dot GF (mom pF I) (mom pF I) ≠ 0)
    (hcut : dot GK (mom pK I) (mom pK I) = 0)
    (hconsF : mom pF (I ++ J) = 0) (hconsK : mom pK (I ++ J) = 0)
    (h4 : (4 : K) ≠ 0) (hn : (I ++ J).Nodup) (hnode : node ∉ I ++ J)
    (hreg : CycCutReg GK pK I J) :
    S.Rel (dot GF (mom pF I) (mom pF I) *
        ((complBlockings I J).map fun bs => t8F (blockFields GF pF eF bs) / 4).sum)
      (f4Amp GK (cutMom pK J node) (cutPol GK pK eK J node) (node :: I)) := by
  have hn' : (J ++ I).Nodup := List.nodup_append_comm.1 hn
  have hnode' : node ∉ J ++ I := fun h => hnode (List.mem_append.2 (List.mem_append.1 h).symm)
  have hdenJ : dot GF (mom pF J) (mom pF J) ≠ 0 := by rwa [compl_mass_eq GF pF hconsF]
  have hcutJ : dot GK (mom pK J) (mom pK J) = 0 := by rwa [compl_mass_eq GK pK hconsK]
  rw [← compl_mass_eq GF pF hconsF, compl_class_sum _ hn]
  exact carrier_class_cut hG hp he hJ hI hdenJ hcutJ h4 hn' hnode' (cycCutReg_symm hreg)

/-- Every block of a class-C blocking is regular on the special side: its infixes are cyclic channels of the F4
range different from `I` and `J`. -/
theorem regular_block_flatReg {I J : List ℕ} {bs : List (List ℕ)} (hb : bs ∈ regularBlockings I J)
    (hreg : CycCutReg GK pK I J) (j : Fin 4) : FlatReg GK pK (blockAt bs j) := by
  obtain ⟨hbs, hI, hJ⟩ := mem_regularBlockings.1 hb
  intro u hu h2
  obtain ⟨hcyc, hlen⟩ := blockAt_infix hbs j hu (ne_nil_of_two_le h2)
  refine hreg u hcyc h2 hlen ?_ ?_
  · intro heq
    rw [heq] at hu
    exact hI ⟨j, hu⟩
  · intro heq
    rw [heq] at hu
    exact hJ ⟨j, hu⟩

/-- **Class C.**  The scaled class-C sum specializes to `0`: each of its terms is a regular `t8F / 4` multiplied by
`D_I`, whose special value is `0`.  Only `D_I = 0` (special), `(4 : K) ≠ 0` and `CycCutReg` are used. -/
theorem regular_class_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {I J : List ℕ}
    (hcut : dot GK (mom pK I) (mom pK I) = 0) (h4 : (4 : K) ≠ 0)
    (hreg : CycCutReg GK pK I J) :
    S.Rel (dot GF (mom pF I) (mom pF I) *
        ((regularBlockings I J).map fun bs => t8F (blockFields GF pF eF bs) / 4).sum) 0 := by
  have hD : S.Rel (dot GF (mom pF I) (mom pF I)) 0 := by
    simpa only [hcut] using rel_dot hG (relV_mom hp I) (relV_mom hp I)
  have hsum := Rel.list_sum (S := S) (regularBlockings I J)
    (f := fun bs => t8F (blockFields GF pF eF bs) / 4)
    (g := fun bs => t8F (blockFields GK pK eK bs) / 4) fun bs hb =>
      (rel_t8F fun j => field_rel hG hp he (regular_block_flatReg hb hreg j)).div (Rel.ofNat 4) h4
  simpa only [zero_mul] using hD.mul hsum

/-! ## Assembly -/

/-- **Two-sided cut of the literal one-F4 amplitude at the interval channel `I`.**  With the `LocalSpec` lifts,
`2 ≤ |I|`, `2 ≤ |J|`, generic `D_I ≠ 0`, special `D_I = 0`, momentum conservation of `I ++ J` on both sides,
`(4 : K) ≠ 0`, distinct labels, a fresh node and the cyclic domain `CycCutReg` (all cyclic channels of the F4
range except `I` and `J`), the scaled literal amplitude specializes to the sum of the two lower literal one-F4
amplitudes: `f4Amp (node :: J)` with node polarization the actual YM numerator `numer I`, and
`f4Amp (node :: I)` with node polarization `numer J`. -/
theorem f4Amp_two_sided_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {I J : List ℕ} {node : ℕ}
    (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length)
    (hden : dot GF (mom pF I) (mom pF I) ≠ 0)
    (hcut : dot GK (mom pK I) (mom pK I) = 0)
    (hconsF : mom pF (I ++ J) = 0) (hconsK : mom pK (I ++ J) = 0)
    (h4 : (4 : K) ≠ 0) (hn : (I ++ J).Nodup) (hnode : node ∉ I ++ J)
    (hreg : CycCutReg GK pK I J) :
    S.Rel (dot GF (mom pF I) (mom pF I) * f4Amp GF pF eF (I ++ J))
      (f4Amp GK (cutMom pK I node) (cutPol GK pK eK I node) (node :: J) +
        f4Amp GK (cutMom pK J node) (cutPol GK pK eK J node) (node :: I)) := by
  have hA := carrier_class_cut hG hp he hI hJ hden hcut h4 hn hnode hreg
  have hB := compl_class_cut hG hp he hI hJ hden hcut hconsF hconsK h4 hn hnode hreg
  have hC := regular_class_cut hG hp he hcut h4 hreg
  rw [f4Amp_three_classes GF pF eF hn, mul_add, mul_add]
  simpa only [add_zero] using (hA.add hB).add hC

end
end YMEYM.ActualF4TwoSidedCut
