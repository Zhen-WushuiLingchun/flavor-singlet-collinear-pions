import YMEYM.Round8Specialization

/-! Relabel the actual tensor recursion by word position and specialize a
generic projection identity to a regular configuration. -/
set_option autoImplicit false

namespace PionProjection.Contact

noncomputable section

open YMEYM TensorGenerators275

def GenericProjectionAt (n : ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j → diff n i j = 0

private theorem splits2_relabel (f : ℕ → ℕ) (w : List ℕ) :
    splits2 (w.map f) = (splits2 w).map fun s => (s.1.map f, s.2.map f) := by
  simp only [splits2, List.length_map, List.map_map, Function.comp_def, List.map_take, List.map_drop]

private theorem splits3_relabel (f : ℕ → ℕ) (w : List ℕ) :
    splits3 (w.map f) = (splits3 w).map fun s => (s.1.map f, s.2.1.map f, s.2.2.map f) := by
  simp only [splits3, splits2_relabel, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def]

section Relabel

variable {K σ : Type*} [Field K] [Fintype σ]

omit [Fintype σ] in
theorem mom_relabel (p : ℕ → σ → K) (f : ℕ → ℕ) (w : List ℕ) :
    mom p (w.map f) = mom (p ∘ f) w := by
  simp [mom, List.map_map]

private theorem numerWith_relabel (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (f : ℕ → ℕ) (w : List ℕ) :
    numerWith G p J (w.map f) = numerWith G (p ∘ f) (fun X => J (X.map f)) w := by
  simp only [numerWith, splits2_relabel, splits3_relabel, List.map_map, Function.comp_def,
    mom_relabel]

private theorem currentFuel_relabel (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (f : ℕ → ℕ) (fuel : ℕ) (w : List ℕ) :
    currentFuel G p e fuel (w.map f) = currentFuel G (p ∘ f) (e ∘ f) fuel w := by
  induction fuel generalizing w with
  | zero => rfl
  | succ fuel ih =>
    simp only [currentFuel, List.length_map]
    split_ifs with h
    · cases w with
      | nil => simp at h
      | cons a w => rfl
    · simp only [mom_relabel, numerWith_relabel, ih]

private theorem numer_relabel (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (f : ℕ → ℕ) (w : List ℕ) :
    numer G p e (w.map f) = numer G (p ∘ f) (e ∘ f) w := by
  simp only [numer, numerWith_relabel, current, List.length_map, currentFuel_relabel]
  rfl

private theorem ymAmp_relabel (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (f : ℕ → ℕ) (w : List ℕ) (hw : w ≠ []) :
    ymAmp G p e (w.map f) = ymAmp G (p ∘ f) (e ∘ f) w := by
  have hlast : (w.map f).getLastD 0 = f (w.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map,
      List.getLast?_eq_some_getLast hw]
    rfl
  simp only [ymAmp_eq, ← List.map_dropLast, numer_relabel, hlast, Function.comp_apply]

variable [CharZero K] [DecidableEq σ]

private theorem projectedTree_relabel (G : Matrix σ σ K) (k : ℕ → σ → K)
    (f : ℕ → ℕ) (w : List ℕ) (i j : ℕ)
    (hinj : Set.InjOn f {a | a ∈ w}) (hi : i ∈ w) (hj : j ∈ w) :
    projectedTree G k (f i) (f j) (w.map f) = projectedTree G (k ∘ f) i j w := by
  have hw : w ≠ [] := List.ne_nil_of_mem hi
  have hflag (a : ℕ) (ha : a ∈ w) :
      (f a = f i ∨ f a = f j) ↔ (a = i ∨ a = j) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (hinj ha hi h)
      · exact Or.inr (hinj ha hj h)
    · rintro (rfl | rfl) <;> simp
  have hroot : w.getLastD 0 ∈ w := by
    cases w with
    | nil => exact (hw rfl).elim
    | cons a sub => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  rw [projectedTree, projectedTree, ymAmp_relabel _ _ _ _ _ hw, ymAmp_eq, ymAmp_eq]
  congr 1
  · apply ActualVectorCutSewing.numer_congr_on_word
    · intros
      rfl
    · intro a ha
      simp only [Function.comp_apply, hflag a ((List.dropLast_sublist w).subset ha)]
  · simp only [Function.comp_apply, hflag _ hroot]

private theorem map_index_word (w : List ℕ) :
    (List.range' 1 w.length).map (fun a => w.getD (a - 1) 0) = w := by
  apply List.ext_getElem
  · simp
  · intro a ha ha'
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_sub_cancel_left]
    exact List.getD_eq_getElem w 0 ha'

/-- Specialization at any nodup word. Only the proper infixes of its
unamputated prefix enter the evaluated denominators. -/
theorem regular_of_generic (G : Matrix σ σ K) (k : ℕ → σ → K) (i j : ℕ) (w : List ℕ)
    (hdiff : GenericProjectionAt w.length)
    (hn : 4 ≤ w.length) (hnd : w.Nodup) (hi : i ∈ w) (hj : j ∈ w) (hij : i ≠ j)
    (hs : G.IsSymm) (hnull : ∀ a ∈ w, dot G (k a) (k a) = 0) (hcons : mom k w = 0)
    (hreg : ∀ X : List ℕ, X <:+: w.dropLast → 2 ≤ X.length → X.length + 2 ≤ w.length →
      dot G (mom k X) (mom k X) ≠ 0) :
    projectedTree G k i j w =
      (-1 : K) ^ (w.length / 2) * CayleyTrees.amplitude (Matrix.toBilin' G) (w.map k) := by
  let std := List.range' 1 w.length
  let f (a : ℕ) := w.getD (a - 1) 0
  have hmap : std.map f = w := map_index_word w
  have hfinj : Set.InjOn f {a | a ∈ std} := by
    intro a ha b hb he
    have ha_pos : a - 1 < w.length := by
      have h := List.mem_range'_1.mp ha
      omega
    have hb_pos : b - 1 < w.length := by
      have h := List.mem_range'_1.mp hb
      omega
    have h := congrArg w.idxOf he
    change w.idxOf (w.getD (a - 1) 0) = w.idxOf (w.getD (b - 1) 0) at h
    rw [List.getD_eq_getElem w 0 ha_pos, List.getD_eq_getElem w 0 hb_pos,
      hnd.idxOf_getElem _ ha_pos, hnd.idxOf_getElem _ hb_pos] at h
    have h₁ := List.mem_range'_1.mp ha
    have h₂ := List.mem_range'_1.mp hb
    omega
  have hiMap : i ∈ std.map f := hmap.symm ▸ hi
  have hjMap : j ∈ std.map f := hmap.symm ▸ hj
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hiMap
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hjMap
  have hab : a ≠ b := fun h => hij (congrArg f h)
  let κ : ℕ → σ → K := k ∘ f
  have hnull' (x : ℕ) (h1 : 1 ≤ x) (hx : x ≤ w.length) : dot G (κ x) (κ x) = 0 :=
    hnull (f x) (by rw [← hmap]; exact List.mem_map.mpr ⟨x, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩)
  have hcons' : mom κ std = 0 := by rw [← mom_relabel, hmap]; exact hcons
  have hreg' (X : List ℕ) (hX : X <:+: std.dropLast) (h2 : 2 ≤ X.length)
      (hu : X.length + 2 ≤ w.length) : dot G (mom κ X) (mom κ X) ≠ 0 := by
    have hm : X.map f <:+: w.dropLast := by
      rw [← hmap, ← List.map_dropLast]
      exact hX.map f
    rw [← mom_relabel]
    exact hreg _ hm (by simpa using h2) (by simpa using hu)
  obtain ⟨hY, hA⟩ := specialization K σ G κ w.length a b std (.refl _) hn hs hnull' hcons' hreg'
  let ev := Residues.pointEval w.length G κ
  have hEq : rawYM w.length a b std =
      (-1 : Func w.length) ^ (w.length / 2) * genericPions w.length std := by
    have h₁ := List.mem_range'_1.mp ha
    have h₂ := List.mem_range'_1.mp hb
    exact sub_eq_zero.mp (hdiff a b h₁.1 (by omega) h₂.1 (by omega) hab)
  rw [hEq] at hY
  have hPhase := ((regularAt_one (ev := ev)).neg.pow (w.length / 2)).mul hA
  have hv := regularAt_unique ev hY hPhase
  have hkin : std.map κ = w.map k := by
    calc
      std.map κ = (std.map f).map k := by simp only [κ, List.map_map]
      _ = w.map k := congrArg (List.map k) hmap
  rw [← projectedTree_relabel G k f std a b hfinj ha hb, hmap, hkin] at hv
  exact hv

end Relabel
end
end PionProjection.Contact
