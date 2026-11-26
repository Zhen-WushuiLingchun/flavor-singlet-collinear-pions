/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-carrier-field-cut-283-20261002/ActualF4CarrierContribution283.lean`.
Original SHA-256 `8f6f70b58e386d640b0cc993171a4721543ef15eab82cee998eecd4338eed01a`. -/
import YMEYM.ActualF4CarrierField283
import YMEYM.ActualF4CollapseSum283

/-!
# Actual F4 carrier contribution at one interval cut (task CF, module 2)

Let `I = head :: tail` and `J` be words with `(I ++ J).Nodup`, `2 ≤ |I|`, `2 ≤ |J|`, and a fresh
label `node ∉ I ++ J`.  Among the literal cyclic four-blockings `fourBlockings (I ++ J)` of the
component-275 one-F4 amplitude, the *carrier* blockings (`carrierBlockings I J`, accepted predecessor)
are those with one block containing `I` as a linear infix.  This module proves

`S.Rel (D_I * Σ_{bs ∈ carrierBlockings I J} t8F (blockFields GF pF eF bs) / 4)
       (f4Amp GK (cutMom pK I node) (cutPol GK pK eK I node) (node :: J))`.

Per carrier blocking (`carrier_block_cut`) the factor `D_I` is moved into the unique carrier slot by
slot-linearity of `t8` (`t8F_update_smul`); that slot takes the scaled field limit of module 1
(`field_cut`, after `collapse_eq_contract`), and the three slots disjoint from `I` specialize
regularly, their collapsed block being the block itself and the cut data being invisible there.  The
original `/4` is kept; the accepted `collapsed_carrier_f4_sum` reindexes the carrier list (with
multiplicity) to `fourBlockings (node :: J)`.

The two other partition classes of `f4Amp (I ++ J)` (blockings in which `I` is split between blocks)
are NOT treated, set to zero or dropped here.  This is not a total one-F4 factorization.
-/

set_option autoImplicit false

namespace YMEYM.ActualF4CarrierContribution283

open Matrix TensorGenerators275 TensorSpecialization281 LocalSpec
  ActualVectorCutCollapsed ActualF4PartitionCollapse283 ActualF4CarrierField283

noncomputable section

variable {A F K σ : Type*} [CommRing A] [Field F] [Field K] [Fintype σ]

/-! ## Structural lemmas -/

/-- `t8` is linear in each of its four slots. -/
theorem t8F_update_smul (X : Fin 4 → Matrix σ σ K) (j : Fin 4) (c : K) :
    t8F (Function.update X j (c • X j)) = c * t8F X := by
  fin_cases j <;>
    simp [t8F, t8, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul] <;> ring

/-- Dictionary between the accepted carrier `collapse` and the accepted YM-cut `contract`: they
agree on every word as soon as the cut block has a non-repeated head. -/
theorem collapse_eq_contract {head node : Nat} {tail : List Nat} (hh : head ∉ tail) :
    ∀ u : List Nat, collapse (head :: tail) node u =
      ActualVectorCutCollapsedWords.contract head tail node u
  | [] => rfl
  | a :: u => by
    have ih := collapse_eq_contract hh (node := node) u
    by_cases ha : a = head
    · have h1 : collapse (head :: tail) node (a :: u) = node :: collapse (head :: tail) node u := by
        simp [collapse, collapseLabel, ha]
      have h2 : ActualVectorCutCollapsedWords.contract head tail node (a :: u) =
          node :: ActualVectorCutCollapsedWords.contract head tail node u := by
        simp [ActualVectorCutCollapsedWords.contract, ha, hh]
      rw [h1, h2, ih]
    · by_cases ht : a ∈ tail
      · have h1 : collapse (head :: tail) node (a :: u) = collapse (head :: tail) node u := by
          simp [collapse, collapseLabel, ha, ht]
        have h2 : ActualVectorCutCollapsedWords.contract head tail node (a :: u) =
            ActualVectorCutCollapsedWords.contract head tail node u := by
          simp [ActualVectorCutCollapsedWords.contract, ht]
        rw [h1, h2, ih]
      · have h1 : collapse (head :: tail) node (a :: u) = a :: collapse (head :: tail) node u := by
          simp [collapse, collapseLabel, ha, ht]
        have h2 : ActualVectorCutCollapsedWords.contract head tail node (a :: u) =
            a :: ActualVectorCutCollapsedWords.contract head tail node u := by
          simp [ActualVectorCutCollapsedWords.contract, ha, ht]
        rw [h1, h2, ih]

theorem blockAt_map_collapse (I : List Nat) (node : Nat) (bs : List (List Nat)) (j : Fin 4) :
    blockAt (bs.map (collapse I node)) j = collapse I node (blockAt bs j) :=
  List.getD_map bs [] (collapse I node)

/-- Distinct slots of a literal four-blocking of a distinct word are disjoint. -/
theorem blockAt_disjoint {w : List Nat} {bs : List (List Nat)} (hn : w.Nodup)
    (hb : bs ∈ fourBlockings w) {i j : Fin 4} (hij : i ≠ j) :
    List.Disjoint (blockAt bs i) (blockAt bs j) := by
  obtain ⟨hl, _, hr⟩ := mem_fourBlockings_iff.1 hb
  have hpw := (List.nodup_flatten.1 (hr.nodup_iff.1 hn)).2
  have hi : (i : Nat) < bs.length := by have := i.isLt; omega
  have hj : (j : Nat) < bs.length := by have := j.isLt; omega
  have hne : (i : Nat) ≠ j := fun h => hij (Fin.ext h)
  unfold blockAt
  rw [List.getD_eq_getElem bs [] hi, List.getD_eq_getElem bs [] hj]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact List.pairwise_iff_getElem.1 hpw _ _ hi hj h
  · exact (List.pairwise_iff_getElem.1 hpw _ _ hj hi h).symm

theorem mem_of_mem_blockAt {w : List Nat} {bs : List (List Nat)} (hb : bs ∈ fourBlockings w)
    (j : Fin 4) {x : Nat} (hx : x ∈ blockAt bs j) : x ∈ w := by
  obtain ⟨_, _, hr⟩ := mem_fourBlockings_iff.1 hb
  rcases getD_mem_or_nil bs j with h | h
  · exact hr.mem_iff.2 (List.mem_flatten.2 ⟨_, h, hx⟩)
  · unfold blockAt at hx
    rw [h] at hx
    simp at hx

theorem blockAt_nodup {w : List Nat} {bs : List (List Nat)} (hn : w.Nodup)
    (hb : bs ∈ fourBlockings w) (j : Fin 4) : (blockAt bs j).Nodup := by
  obtain ⟨_, _, hr⟩ := mem_fourBlockings_iff.1 hb
  rcases getD_mem_or_nil bs j with h | h
  · exact (List.nodup_flatten.1 (hr.nodup_iff.1 hn)).1 _ h
  · unfold blockAt
    rw [h]
    exact List.nodup_nil

theorem blockAt_ne_nil {w : List Nat} {bs : List (List Nat)} (hb : bs ∈ fourBlockings w)
    (j : Fin 4) : blockAt bs j ≠ [] := by
  obtain ⟨hl, hp, _⟩ := mem_fourBlockings_iff.1 hb
  have hj : (j : Nat) < bs.length := by have := j.isLt; omega
  unfold blockAt
  rw [List.getD_eq_getElem bs [] hj]
  exact hp _ (List.getElem_mem hj)

theorem exists_third_slot : ∀ s j : Fin 4, ∃ k : Fin 4, k ≠ s ∧ k ≠ j := by decide

/-- No infix of a block of a carrier blocking is the complementary word `J`: a third, nonempty block
would have no label left. -/
theorem carrier_infix_ne_compl {I J : List Nat} {bs : List (List Nat)} (hn : (I ++ J).Nodup)
    (hb : bs ∈ carrierBlockings I J) (j : Fin 4) {v : List Nat} (hv : v <:+: blockAt bs j) :
    v ≠ J := by
  rintro rfl
  obtain ⟨hbs, slot, hslot⟩ := mem_carrierBlockings.1 hb
  obtain ⟨k, hks, hkj⟩ := exists_third_slot slot j
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (blockAt_ne_nil hbs k)
  rcases List.mem_append.1 (mem_of_mem_blockAt hbs k hx) with hxI | hxJ
  · exact List.disjoint_left.1 (blockAt_disjoint hn hbs hks) hx (hslot.subset hxI)
  · exact List.disjoint_left.1 (blockAt_disjoint hn hbs hkj) hx (hv.subset hxJ)

/-! ## The carrier denominator domain -/

/-- Exact special-side denominator domain of the carrier contribution: in every carrier blocking,
every infix of length at least two of every block, other than `I` itself, has nonzero mass.  (This is
exactly the set of special denominators evaluated by the four scaled/regular slot fields.) -/
def CarrierFieldReg (G : Matrix σ σ K) (p : Nat → σ → K) (I J : List Nat) : Prop :=
  ∀ bs ∈ carrierBlockings I J, ∀ j : Fin 4, FieldCutReg G p I (blockAt bs j)

/-- Cyclic F4 regularity of the full ordering `I ++ J` on every cyclic channel of the F4 range except
the cut channel `I` and its complement `J` (the `CycFlatReg` domain of component 281 with these two
channels removed; under momentum conservation the two have the same mass). -/
def CycCutReg (G : Matrix σ σ K) (p : Nat → σ → K) (I J : List Nat) : Prop :=
  ∀ u : List Nat, (∃ v ∈ rotations (I ++ J), u <:+: v) → 2 ≤ u.length →
    u.length + 3 ≤ (I ++ J).length → u ≠ I → u ≠ J → dot G (mom p u) (mom p u) ≠ 0

theorem CycCutReg.carrierFieldReg {G : Matrix σ σ K} {p : Nat → σ → K} {I J : List Nat}
    (hn : (I ++ J).Nodup) (h : CycCutReg G p I J) : CarrierFieldReg G p I J := by
  intro bs hb j v hv h2 hne
  obtain ⟨hcyc, hlen⟩ := blockAt_infix (mem_carrierBlockings.1 hb).1 j hv (ne_nil_of_two_le h2)
  exact h v hcyc h2 hlen hne (carrier_infix_ne_compl hn hb j hv)

variable {S : LocalSpec A F K} {GF : Matrix σ σ F} {GK : Matrix σ σ K}
  {pF eF : Nat → σ → F} {pK eK : Nat → σ → K}

/-! ## One carrier blocking -/

/-- One literal carrier blocking: the factor `D_I` enters the unique carrier slot, which takes the
scaled field limit; the three slots disjoint from `I` specialize regularly.  The `/4` is kept. -/
theorem carrier_block_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail J : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (h4 : (4 : K) ≠ 0)
    (hn : ((head :: tail) ++ J).Nodup) (hnode : node ∉ (head :: tail) ++ J)
    {bs : List (List Nat)} (hb : bs ∈ carrierBlockings (head :: tail) J)
    (hreg : ∀ j : Fin 4, FieldCutReg GK pK (head :: tail) (blockAt bs j)) :
    S.Rel (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) *
        (t8F (blockFields GF pF eF bs) / 4))
      (t8F (blockFields GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (bs.map (collapse (head :: tail) node))) / 4) := by
  obtain ⟨hbs, slot, hslot⟩ := mem_carrierBlockings.1 hb
  have hh : head ∉ tail := (List.nodup_cons.mp (hslot.nodup (blockAt_nodup hn hbs slot))).1
  have hIne : (head :: tail) ≠ [] := List.cons_ne_nil _ _
  have hnb : ∀ j : Fin 4, node ∉ blockAt bs j := fun j h => hnode (mem_of_mem_blockAt hbs j h)
  rw [← mul_div_assoc, ← t8F_update_smul (blockFields GF pF eF bs) slot]
  refine (rel_t8F fun i => ?_).div (Rel.ofNat 4) h4
  by_cases hi : i = slot
  · rw [hi, Function.update_self]
    change S.RelM (_ • field GF pF eF (blockAt bs slot))
      (field GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (blockAt (bs.map (collapse (head :: tail) node)) slot))
    rw [blockAt_map_collapse, collapse_eq_contract hh]
    exact field_cut hG hp he hI hden hcut (blockAt_nodup hn hbs slot) (hnb slot) hslot (hreg slot)
  · rw [Function.update_of_ne hi]
    change S.RelM (field GF pF eF (blockAt bs i))
      (field GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (blockAt (bs.map (collapse (head :: tail) node)) i))
    have hdis : List.Disjoint (blockAt bs i) (head :: tail) :=
      List.disjoint_left.2 fun x hx hxI =>
        List.disjoint_left.1 (blockAt_disjoint hn hbs hi) hx (hslot.subset hxI)
    have hnot : ¬ (head :: tail) <:+: blockAt bs i := fun h =>
      List.disjoint_left.1 hdis (h.subset List.mem_cons_self) List.mem_cons_self
    rw [blockAt_map_collapse, collapse_disjoint node hIne hdis,
      field_cut_data_congr GK pK eK (head :: tail) (hnb i)]
    exact field_rel hG hp he ((hreg i).flatReg hnot)

/-! ## The carrier contribution -/

/-- **Carrier contribution at the cut `I`.**  The scaled literal carrier part of the original
one-F4 block sum (original `/4`) specializes to the literal lower amplitude `f4Amp (node :: J)` on the
cut data (node momentum `mom I`, node polarization `numer I`). -/
theorem carrier_contribution_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail J : List Nat}
    (hI : 2 ≤ (head :: tail).length) (hJ : 2 ≤ J.length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (h4 : (4 : K) ≠ 0)
    (hn : ((head :: tail) ++ J).Nodup) (hnode : node ∉ (head :: tail) ++ J)
    (hreg : CarrierFieldReg GK pK (head :: tail) J) :
    S.Rel (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) *
        ((carrierBlockings (head :: tail) J).map fun bs => t8F (blockFields GF pF eF bs) / 4).sum)
      (f4Amp GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (node :: J)) := by
  rw [← collapsed_carrier_f4_sum GK (cutMom pK (head :: tail) node)
      (cutPol GK pK eK (head :: tail) node) (head :: tail) J node hI hJ hn hnode,
    ← List.sum_map_mul_left]
  exact Rel.list_sum _ fun bs hb =>
    carrier_block_cut hG hp he hI hden hcut h4 hn hnode hb (hreg bs hb)

/-- The same statement on the sufficient cyclic domain `CycCutReg` (all cyclic channels of `I ++ J`
of the F4 range except the cut channel `I` and its complement `J`). -/
theorem carrier_contribution_cut_of_cyc
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail J : List Nat}
    (hI : 2 ≤ (head :: tail).length) (hJ : 2 ≤ J.length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (h4 : (4 : K) ≠ 0)
    (hn : ((head :: tail) ++ J).Nodup) (hnode : node ∉ (head :: tail) ++ J)
    (hreg : CycCutReg GK pK (head :: tail) J) :
    S.Rel (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) *
        ((carrierBlockings (head :: tail) J).map fun bs => t8F (blockFields GF pF eF bs) / 4).sum)
      (f4Amp GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (node :: J)) :=
  carrier_contribution_cut hG hp he hI hJ hden hcut h4 hn hnode (hreg.carrierFieldReg hn)

end
end YMEYM.ActualF4CarrierContribution283
