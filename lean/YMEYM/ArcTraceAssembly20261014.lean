import YMEYM.ArcPositionPolynomial20261014

/-! Literal ordered matrix products, with finite proper-length choices explicitly
identified with the predecessor's positive compositions. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped BigOperators Classical

namespace YMEYM.CyclicCurrentTraceAssembly20261014
open Matrix MvPolynomial
open YMEYM.CyclicSourceCounting20261014
noncomputable section
variable {K : Type*} [CommRing K] {h : ℕ} [NeZero h]

abbrev Choices (h b : ℕ) := Fin b → ProperLen h

def choiceList {b : ℕ} (q : Choices h b) : List ℕ :=
  List.ofFn (fun a => (q a).val.val)

def choiceTotal {b : ℕ} (q : Choices h b) : ℕ := (choiceList q).sum

def choiceWeight : {b : ℕ} → (Fin b → SlotCoeff K h) → ZMod h → Choices h b → K
  | 0, _, _, _ => 1
  | b + 1, c, s, q =>
      c 0 s (q 0).val.val * choiceWeight (fun a : Fin b => c a.succ)
        (s + ((q 0).val.val : ZMod h)) (fun a : Fin b => q a.succ)

def slotProduct {b : ℕ} (c : Fin b → SlotCoeff K h) : ColorMatrix K h :=
  (List.ofFn (fun a => arcSlot (c a))).prod

def choicesSuccEquiv (h b : ℕ) : ProperLen h × Choices h b ≃ Choices h (b + 1) where
  toFun x := Fin.cons x.1 x.2
  invFun q := (q 0, fun a => q a.succ)
  left_inv x := by simp
  right_inv q := by funext a; exact Fin.cases rfl (fun _ => rfl) a

theorem sum_choices_succ {b : ℕ} (f : Choices h (b + 1) → K) :
    (∑ q, f q) = ∑ n : ProperLen h, ∑ q : Choices h b, f (Fin.cons n q) := by
  rw [← (choicesSuccEquiv h b).sum_comp f, Fintype.sum_prod_type]
  rfl

@[simp] theorem choiceList_cons {b : ℕ} (n : ProperLen h) (q : Choices h b) :
    choiceList (Fin.cons n q) = n.val.val :: choiceList q := by
  simp [choiceList, List.ofFn_succ]

@[simp] theorem choiceTotal_cons {b : ℕ} (n : ProperLen h) (q : Choices h b) :
    choiceTotal (Fin.cons n q) = n.val.val + choiceTotal q := by
  simp [choiceTotal]

@[simp] theorem slotProduct_succ {b : ℕ} (c : Fin (b + 1) → SlotCoeff K h) :
    slotProduct c = arcSlot (c 0) * slotProduct (fun a : Fin b => c a.succ) := by
  simp [slotProduct, List.ofFn_succ]

/-- Scalar path weights in explicit slot order, with the entire prefix offset. -/
theorem choiceWeight_eq_prod {b : ℕ} (c : Fin b → SlotCoeff K h)
    (s : ZMod h) (q : Choices h b) :
    choiceWeight c s q = ∏ a : Fin b,
      c a (s + (((choiceList q).take a.val).sum : ZMod h)) (q a).val.val := by
  induction b generalizing s with
  | zero => simp [choiceWeight]
  | succ b ih =>
    rw [choiceWeight, Fin.prod_univ_succ, ih]
    simp only [List.ofFn_succ, choiceList, Fin.val_zero, List.take_zero, List.sum_nil,
      Nat.cast_zero, add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    simp [Fin.val_succ, List.take_succ_cons, Nat.cast_add, add_assoc]

/-- Fresh actual matrix multiplication keeps only the end-to-start path. -/
theorem slotProduct_entry {b : ℕ} (c : Fin b → SlotCoeff K h) (s t : ZMod h) :
    slotProduct c s t = ∑ q : Choices h b,
      if s + (choiceTotal q : ZMod h) = t then
        monomial (pathDegree s (choiceTotal q)) (choiceWeight c s q) else 0 := by
  induction b generalizing s with
  | zero =>
    simp [slotProduct, choiceTotal, choiceList, choiceWeight, Matrix.one_apply,
      MvPolynomial.monomial_zero]
  | succ b ih =>
    rw [slotProduct_succ, arcSlot_mul_entry, sum_choices_succ]
    apply Finset.sum_congr rfl
    intro n hn
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have he : s + (n.val.val : ZMod h) + (choiceTotal q : ZMod h) =
        s + ((n.val.val + choiceTotal q : ℕ) : ZMod h) := by
      simp [Nat.cast_add, add_assoc]
    by_cases ht : s + ((n.val.val + choiceTotal q : ℕ) : ZMod h) = t
    · simp only [choiceTotal_cons, choiceWeight, Fin.cons_zero, Fin.cons_succ,
        he, ht, ite_true, MvPolynomial.monomial_mul_monomial]
      rw [pathDegree_add]
    · simp only [choiceTotal_cons, choiceWeight, Fin.cons_zero, Fin.cons_succ,
        he, ht, ite_false, mul_zero]

theorem composition_block_proper {b : ℕ} (hb : 2 ≤ b) (c : Lengths h b)
    (a : Fin c.val.length) : c.val.blocksFun a < h := by
  have hh : 0 < h := NeZero.pos h
  apply (Composition.ne_single_iff hh).mp
  intro he
  have hl := congrArg Composition.length he
  have hc := c.property
  simp only [Composition.single_length] at hl
  omega

def compositionChoices {b : ℕ} (hb : 2 ≤ b) (c : Lengths h b) : Choices h b :=
  fun a => ⟨⟨c.val.blocksFun (Fin.cast c.property.symm a),
      composition_block_proper hb c _⟩, c.val.one_le_blocksFun _⟩

theorem choiceList_compositionChoices {b : ℕ} (hb : 2 ≤ b) (c : Lengths h b) :
    choiceList (compositionChoices hb c) = c.val.blocks := by
  rcases c with ⟨c, hc⟩
  subst b
  simp [choiceList, compositionChoices]

theorem choiceTotal_compositionChoices {b : ℕ} (hb : 2 ≤ b) (c : Lengths h b) :
    choiceTotal (compositionChoices hb c) = h := by
  rw [choiceTotal, choiceList_compositionChoices, c.val.blocks_sum]

def choicesComposition {b : ℕ} (q : {q : Choices h b // choiceTotal q = h}) :
    Lengths h b :=
  ⟨{ blocks := choiceList q.val
     blocks_pos := by
       intro n hn
       obtain ⟨a, rfl⟩ := (List.mem_ofFn).mp hn
       exact (q.val a).property
     blocks_sum := q.property }, by simp [Composition.length, choiceList]⟩

/-- The same positive-composition type, with neither quotienting nor 1/h. -/
def choicesCompositionEquiv {b : ℕ} (hb : 2 ≤ b) :
    {q : Choices h b // choiceTotal q = h} ≃ Lengths h b where
  toFun := choicesComposition
  invFun c := ⟨compositionChoices hb c, choiceTotal_compositionChoices hb c⟩
  left_inv q := by
    apply Subtype.ext
    have he : choiceList (compositionChoices hb (choicesComposition q)) = choiceList q.val :=
      choiceList_compositionChoices hb (choicesComposition q)
    have hp := List.ofFn_injective he
    funext a
    apply Subtype.ext
    apply Fin.ext
    exact congrFun hp a
  right_inv c := by
    apply Subtype.ext
    apply Composition.ext
    exact choiceList_compositionChoices hb c

/-- Exactly the root-card ordered weight on the predecessor Index(h,b). -/
def indexWeight {b : ℕ} (c : Fin b → SlotCoeff K h) (x : Index h b) : K :=
  ∏ a : Fin b, c a (x.1 + (((x.2.val.blocks.take a.val).sum : ℕ) : ZMod h))
    (x.2.val.blocksFun (Fin.cast x.2.property.symm a))

theorem choiceWeight_compositionChoices {b : ℕ} (hb : 2 ≤ b)
    (c : Fin b → SlotCoeff K h) (s : ZMod h) (l : Lengths h b) :
    choiceWeight c s (compositionChoices hb l) = indexWeight c (s, l) := by
  rw [choiceWeight_eq_prod, choiceList_compositionChoices]
  rfl

theorem slotProduct_top_diagonal {b : ℕ} (c : Fin b → SlotCoeff K h) (s : ZMod h) :
    (slotProduct c s s).coeff (topDegree h) = ∑ q : Choices h b,
      if choiceTotal q = h then choiceWeight c s q else 0 := by
  rw [slotProduct_entry, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases ht : choiceTotal q = h
  · simp [ht, pathDegree_full, ZMod.natCast_self, MvPolynomial.coeff_monomial]
  · have hd : pathDegree s (choiceTotal q) ≠ topDegree h := by
      simpa [pathDegree_eq_top_iff] using ht
    split_ifs <;> simp [ht, hd, MvPolynomial.coeff_monomial]

/-- Actual top squarefree coefficient of the literal matrix trace.
All slot weights may differ. The theorem is a CommRing identity for arbitrary
h>0 and b>=2, hence applies at h>=2 and also vanishes when b>h. -/
theorem actual_trace_top_assembly {b : ℕ} (hb : 2 ≤ b)
    (c : Fin b → SlotCoeff K h) :
    (Matrix.trace (slotProduct c)).coeff (topDegree h) = ∑ x : Index h b, indexWeight c x := by
  simp only [Matrix.trace, Matrix.diag_apply, MvPolynomial.coeff_sum, slotProduct_top_diagonal]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s hs
  calc
    (∑ q : Choices h b, if choiceTotal q = h then choiceWeight c s q else 0) =
        ∑ q : {q : Choices h b // choiceTotal q = h}, choiceWeight c s q.val := by
      exact Finset.sum_congr_set {q | choiceTotal q = h} _ _
        (by intro q hq; change choiceTotal q = h at hq; simp [hq])
        (by intro q hq; change ¬choiceTotal q = h at hq; simp [hq])
    _ = ∑ l : Lengths h b, indexWeight c (s, l) := by
      rw [← (choicesCompositionEquiv hb).symm.sum_comp (fun q => choiceWeight c s q.val)]
      apply Finset.sum_congr rfl
      intro l hl
      exact choiceWeight_compositionChoices hb c s l

theorem actual_trace_top_assembly_literal {b : ℕ} (hb : 2 ≤ b)
    (c : Fin b → SlotCoeff K h) :
    (Matrix.trace ((List.ofFn (fun a => arcSlot (c a))).prod)).coeff (topDegree h) =
      ∑ x : Index h b, ∏ a : Fin b,
        c a (x.1 + (((x.2.val.blocks.take a.val).sum : ℕ) : ZMod h))
          (x.2.val.blocksFun (Fin.cast x.2.property.symm a)) :=
  actual_trace_top_assembly hb c

theorem actual_trace_top_vanishes_of_lt {b : ℕ} (hb : 2 ≤ b) (hhb : h < b)
    (c : Fin b → SlotCoeff K h) :
    (Matrix.trace (slotProduct c)).coeff (topDegree h) = 0 := by
  rw [actual_trace_top_assembly hb]
  have hi : IsEmpty (Index h b) := ⟨fun x => by
    have hl := x.2.val.length_le
    have he := x.2.property
    omega⟩
  simp

end
end YMEYM.CyclicCurrentTraceAssembly20261014
