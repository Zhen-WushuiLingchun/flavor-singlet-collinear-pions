/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-interior-gap-domain-20261003/CyclicInfixExact20261003.lean`.
Original SHA-256 `d99fa9c1dc73fd630af0fed3dea98b98683b0f6aec656f8acdc398d24ad7d938`. -/
import YMEYM.SepwordCyclicSupport283

/-! Literal cyclic infixes, membership tags and exact side-word uniqueness.
All lemmas are positional; numerical momenta and propagators are absent. -/
set_option autoImplicit false

namespace YMEYM.CyclicInfixExact20261003

open YMEYM.TensorGenerators275 YMEYM.SepwordCyclicSupport283

variable {α : Type*}

def CyclicInfix (u W : List α) : Prop := ∃ n : ℕ, u <:+: W.rotate n

theorem cyclicInfix_of_rotations {u W : List ℕ}
    (h : ∃ V ∈ rotations W, u <:+: V) : CyclicInfix u W := by
  obtain ⟨V, hV, hu⟩ := h
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hV
  refine ⟨n, ?_⟩
  rw [List.rotate_eq_drop_append_take (List.mem_range.mp hn).le]
  exact hu

theorem CyclicInfix.nodup {u W : List α} (h : CyclicInfix u W) (hW : W.Nodup) : u.Nodup := by
  obtain ⟨n, hu⟩ := h
  exact hu.nodup ((List.rotate_perm W n).nodup_iff.mpr hW)

theorem CyclicInfix.subset {u W : List α} (h : CyclicInfix u W) :
    ∀ x ∈ u, x ∈ W := by
  obtain ⟨n, hu⟩ := h
  intro x hx
  exact (List.rotate_perm W n).mem_iff.mp (hu.subset hx)

theorem rotate_back (W : List α) (n : ℕ) :
    (W.rotate n).rotate (W.length - n % W.length) = W := by
  by_cases hn : W = []
  · simp [hn]
  have hl := List.length_pos_of_ne_nil hn
  have ht : n % W.length ≤ W.length := (Nat.mod_lt n hl).le
  calc
    _ = (W.rotate (n % W.length)).rotate (W.length - n % W.length) := by rw [List.rotate_mod]
    _ = W := by rw [List.rotate_rotate, Nat.add_sub_cancel' ht, List.rotate_length]

theorem CyclicInfix.rotate {u W : List α} (h : CyclicInfix u W) (n : ℕ) :
    CyclicInfix u (W.rotate n) := by
  obtain ⟨k, hu⟩ := h
  refine ⟨W.length - n % W.length + k, ?_⟩
  rw [← List.rotate_rotate, rotate_back]
  exact hu

/-- A cyclic infix can be rooted at its first letter without changing it. -/
theorem cyclic_prefix_of_infix {u W : List α} (h : CyclicInfix u W) :
    ∃ n : ℕ, u <+: W.rotate n := by
  obtain ⟨n, A, B, heq⟩ := h
  refine ⟨n + A.length, ?_⟩
  rw [← List.rotate_rotate, ← heq, List.append_assoc, List.rotate_append_length_eq]
  exact (List.prefix_append u B).trans (List.prefix_append (u ++ B) A)

/-- Exact membership tags of a proper nonempty cyclic infix form two runs. -/
theorem cyclicBlock_of_mem_tags (f : α → Bool) {u W : List α}
    (hu : CyclicInfix u W) (hW : W.Nodup) (h0 : 0 < u.length) (hlt : u.length < W.length)
    (htag : ∀ x ∈ W, f x = true ↔ x ∈ u) : CyclicBlock f W := by
  obtain ⟨n, V, heq⟩ := cyclic_prefix_of_infix hu
  have hn : (u ++ V).Nodup := by
    rw [heq]
    exact (List.rotate_perm W n).nodup_iff.mpr hW
  have hd := (List.nodup_append'.mp hn).2.2
  have hV0 : 0 < V.length := by
    have hh := congrArg List.length heq
    simp only [List.length_append, List.length_rotate] at hh
    omega
  have hU : u.map f = List.replicate u.length true := by
    calc
      _ = u.map (fun _ => true) := by
        apply List.map_congr_left
        intro x hx
        exact (htag x (hu.subset x hx)).mpr hx
      _ = _ := by simp
  have hV : V.map f = List.replicate V.length false := by
    calc
      _ = V.map (fun _ => false) := by
        apply List.map_congr_left
        intro x hx
        have hxW : x ∈ W := (List.rotate_perm W n).mem_iff.mp
          (heq ▸ List.mem_append_right u hx)
        have hxU : x ∉ u := fun hh => List.disjoint_left.mp hd hh hx
        have hf : f x ≠ true := fun hh => hxU ((htag x hxW).mp hh)
        cases hf' : f x <;> simp_all
      _ = _ := by simp
  exact ⟨n, u.length, V.length, h0, hV0, by rw [← heq, List.map_append, hU, hV]⟩

/-- The complementary membership tags describe the other cyclic block. -/
theorem CyclicBlock.negate {f : α → Bool} {W : List α} (h : CyclicBlock f W) :
    CyclicBlock (fun x => !(f x)) W := by
  obtain ⟨n, m, k, hm, hk, heq⟩ := h
  have hr : (List.replicate m true ++ List.replicate k false).rotate m =
      List.replicate k false ++ List.replicate m true := by
    simpa using List.rotate_append_length_eq (List.replicate m true) (List.replicate k false)
  refine ⟨n + m, k, m, hk, hm, ?_⟩
  calc
    _ = ((W.rotate (n + m)).map f).map Bool.not := by rw [List.map_map]; rfl
    _ = _ := by
      rw [← List.rotate_rotate, List.map_rotate, heq, hr, List.map_append]
      simp

theorem prefix_head_eq {a b : α} {u v : List α} (h : a :: u <+: b :: v) : a = b := by
  obtain ⟨R, hR⟩ := h
  exact (List.cons.inj hR).1

/-- A prefix cannot pass a nonempty block whose letters it avoids. -/
theorem prefix_before_disjoint_block (u A B C : List α) (hB : B ≠ [])
    (hu : u <+: A ++ B ++ C) (hd : List.Disjoint u B) : u <+: A := by
  induction A generalizing u with
  | nil =>
    cases u with
    | nil => simp
    | cons x u =>
      obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hB
      have he : x = b := prefix_head_eq hu
      exact False.elim (List.disjoint_left.mp hd (List.mem_cons_self) (he ▸ List.mem_cons_self))
  | cons a A ih =>
    cases u with
    | nil => simp
    | cons x u =>
      have hh : x = a := prefix_head_eq hu
      subst x
      exact (List.prefix_cons_inj a).mpr (ih u ((List.prefix_cons_inj a).mp hu)
        (List.disjoint_left.mpr
          (fun y hy hyB => List.disjoint_left.mp hd (List.mem_cons_of_mem a hy) hyB)))

/-- For a Nodup cyclic word split into two nonempty sides, membership of
one side determines its actual ordered cyclic infix, including its root. -/
theorem cyclic_infix_eq_side {U V u : List α} (hW : (U ++ V).Nodup)
    (hU : U ≠ []) (hV : V ≠ []) (hu : CyclicInfix u (U ++ V))
    (hmem : ∀ x, x ∈ u ↔ x ∈ U) : u = U := by
  have hnu := hu.nodup hW
  have hnU := (List.nodup_append'.mp hW).1
  have hdUV := (List.nodup_append'.mp hW).2.2
  have hlen : u.length = U.length :=
    (List.perm_ext_iff_of_nodup hnu hnU).mpr hmem |>.length_eq
  have h0 : 0 < u.length := by rw [hlen]; exact List.length_pos_of_ne_nil hU
  have hduV : List.Disjoint u V := List.disjoint_left.mpr
    (fun x hx hxV => List.disjoint_left.mp hdUV ((hmem x).mp hx) hxV)
  obtain ⟨n, hp⟩ := cyclic_prefix_of_infix hu
  let k := n % (U ++ V).length
  have hk : k < (U ++ V).length := Nat.mod_lt _ (by simp [List.length_append]; omega)
  have hpk : u <+: (U ++ V).rotate k := by simpa only [k, List.rotate_mod] using hp
  rw [List.rotate_eq_drop_append_take hk.le] at hpk
  by_cases hku : k ≤ U.length
  · rw [List.drop_append_of_le_length hku, List.take_append_of_le_length hku] at hpk
    have hpU := prefix_before_disjoint_block u (U.drop k) V (U.take k) hV
      (by simpa only [List.append_assoc] using hpk) hduV
    have hh := hpU.length_le
    rw [List.length_drop, hlen] at hh
    have hk0 : k = 0 := by have := List.length_pos_of_ne_nil hU; omega
    simp only [hk0, List.drop_zero] at hpU
    exact hpU.eq_of_length hlen
  · have hku' : U.length ≤ k := by omega
    rw [List.drop_append, List.take_append, List.drop_eq_nil_of_le hku',
      List.take_of_length_le hku', List.nil_append] at hpk
    have hd0 : V.drop (k - U.length) ≠ [] := by
      apply List.ne_nil_of_length_pos
      simp only [List.length_drop]
      simp only [List.length_append] at hk
      omega
    obtain ⟨a, A, ha⟩ := List.exists_cons_of_ne_nil hd0
    obtain ⟨b, B, hb⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h0)
    rw [ha, hb] at hpk
    have hab : b = a := prefix_head_eq hpk
    have hbU : b ∈ u := by rw [hb]; exact List.mem_cons_self
    have haV : a ∈ V := List.mem_of_mem_drop
      (by rw [ha]; exact List.mem_cons_self)
    exact False.elim (List.disjoint_left.mp hduV hbU (hab ▸ haV))

end YMEYM.CyclicInfixExact20261003
