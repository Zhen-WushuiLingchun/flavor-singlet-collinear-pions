import YMEYM.ActualCayleyKK148
import YMEYM.DiskShufflePrimitive

/-! A globally primitive, fixed-label-support function from the actual
on-shell Cayley numerator. Finite support, rather than a Fintype instance
on the ambient natural-number labels, supplies the Gram deformation in 148.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace YMEYM.ActualCayleyPrimitive153
noncomputable section
open CayleyTrees DiskKernelRows CayleyRowIdentity DiskShufflePrimitive

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The actual numerator on the permutations of one fixed label word, zero
on all other words. This support mask is part of the definition. -/
def maskedNumer (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (H W : List ℕ) : K :=
  if W.Perm H then numer B (W.map k) else 0

/-- Transfer 148 through the finite subtype of labels occurring in H.
The ambient label type stays Nat, with no finiteness assumption on it. -/
theorem numerator_shuffle_zero_nat (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hs : ∀ x y, B x y = B y x) (H : List ℕ)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hn : ∀ i ∈ H, B (k i) (k i) = 0)
    (hz : prop B (H.map k) = 0)
    (hr : ∀ T : List ℕ, T.Subperm H → 3 ≤ T.length → T.length < H.length →
      T.length % 2 = 1 → prop B (T.map k) ≠ 0)
    (u v : List ℕ) (hu : u ≠ []) (hv : v ≠ []) (hp : (u ++ v).Perm H) :
    ((shuffles u v).map fun r => numer B (r.map k)).sum = 0 := by
  let A := {i : ℕ // i ∈ H.toFinset}
  let U : List A := u.attachWith (fun i => i ∈ H.toFinset) (fun i hi =>
    List.mem_toFinset.mpr (hp.mem_iff.mp (List.mem_append_left v hi)))
  let W : List A := v.attachWith (fun i => i ∈ H.toFinset) (fun i hi =>
    List.mem_toFinset.mpr (hp.mem_iff.mp (List.mem_append_right u hi)))
  let p : A → V := fun i => k i.val
  have hU : U.map Subtype.val = u := List.attachWith_map_subtype_val _
  have hW : W.map Subtype.val = v := List.attachWith_map_subtype_val _
  have hmap : (U ++ W).map Subtype.val = u ++ v := by
    rw [List.map_append, hU, hW]
  have hperm : ((U ++ W).map Subtype.val).Perm H := by rw [hmap]; exact hp
  have hlen : (U ++ W).length = H.length := by simpa only [List.length_map] using hperm.length_eq
  have hnd' : (U ++ W).Nodup := List.Nodup.of_map Subtype.val (hperm.nodup_iff.mpr hnd)
  have hUpos : U ≠ [] := by
    intro he
    apply hu
    rw [← hU, he, List.map_nil]
  have hWpos : W ≠ [] := by
    intro he
    apply hv
    rw [← hW, he, List.map_nil]
  have hn' : ∀ i ∈ U ++ W, B (p i) (p i) = 0 := by
    intro i hi
    exact hn i.val (List.mem_toFinset.mp i.property)
  have hz' : prop B ((U ++ W).map p) = 0 := by
    have he := (hperm.map k).sum_eq
    simp only [List.map_map, Function.comp_def] at he
    unfold prop total
    change B (((U ++ W).map (fun i : A => k i.val)).sum)
      (((U ++ W).map (fun i : A => k i.val)).sum) = 0
    rw [he]
    exact hz
  have hr' : ∀ T : List A, T.Subperm (U ++ W) → 3 ≤ T.length →
      T.length < (U ++ W).length → T.length % 2 = 1 → prop B (T.map p) ≠ 0 := by
    intro T hT hT3 hTl hTo
    have hpermT : (T.map Subtype.val).Subperm H :=
      (hT.map Subtype.val_injective).trans hperm.subperm
    have hh := hr (T.map Subtype.val) hpermT (by simpa using hT3)
      (by simpa only [List.length_map, ← hlen] using hTl) (by simpa using hTo)
    simpa only [List.map_map, Function.comp_def, p] using hh
  have hzero := ActualCayleyKK148.numerator_shuffle_zero B p hs U W hUpos hWpos hnd'
    (by omega) (by omega) hn' hz' hr'
  have heq : ((shuffles u v).map fun r => numer B (r.map k)).sum =
      ((shuffles U W).map fun r => numer B (r.map p)).sum := by
    rw [← hU, ← hW, shuffles_map, List.map_map]
    simp only [Function.comp_def, List.map_map, p]
    rfl
  rw [heq]
  exact hzero

omit [CharZero K] in
theorem maskedNumer_on_support (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (H W : List ℕ) (hW : W.Perm H) : maskedNumer B k H W = numer B (W.map k) := by
  simp only [maskedNumer, hW, ite_true]

omit [CharZero K] in
theorem maskedNumer_off_support (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (H W : List ℕ) (hW : ¬ W.Perm H) : maskedNumer B k H W = 0 := by
  simp only [maskedNumer, hW, ite_false]

/-- Fixed-support actual Cayley amplitudes are a global primitive word
function. Unsupported shuffles vanish termwise; supported shuffles use
the finite-support lifting of 148. -/
theorem maskedNumer_primitive (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V)
    (hs : ∀ x y, B x y = B y x) (H : List ℕ)
    (hnd : H.Nodup) (h3 : 3 ≤ H.length) (ho : H.length % 2 = 1)
    (hn : ∀ i ∈ H, B (k i) (k i) = 0)
    (hz : prop B (H.map k) = 0)
    (hr : ∀ T : List ℕ, T.Subperm H → 3 ≤ T.length → T.length < H.length →
      T.length % 2 = 1 → prop B (T.map k) ≠ 0) :
    Primitive (maskedNumer B k H) := by
  constructor
  · apply maskedNumer_off_support B k H []
    intro he
    have := he.length_eq
    simp only [List.length_nil] at this
    omega
  · intro u v hu hv
    unfold shuffleSum
    by_cases hp : (u ++ v).Perm H
    · have hh := numerator_shuffle_zero_nat B k hs H hnd h3 ho hn hz hr u v hu hv hp
      rw [← hh]
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hrsh
      exact maskedNumer_on_support B k H r ((perm_of_mem_shuffles u v r hrsh).trans hp)
    · apply List.sum_eq_zero
      intro z hzmem
      obtain ⟨r, hrsh, rfl⟩ := List.mem_map.mp hzmem
      apply maskedNumer_off_support B k H r
      intro hrH
      exact hp ((perm_of_mem_shuffles u v r hrsh).symm.trans hrH)

end
end YMEYM.ActualCayleyPrimitive153
