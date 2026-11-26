import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.List.Nodup

/-! Extend a finite duplicate-free exterior word to an injective relabeling
of every natural-number label. -/
set_option autoImplicit false
namespace YMEYM.ExteriorLabelEquivalence185
noncomputable section

private theorem map_nodup_lists_by_permutation (A B : List ℕ)
    (hA : A.Nodup) (hB : B.Nodup) (hlen : A.length = B.length) :
    ∃ σ : Equiv.Perm ℕ, A.map σ = B := by
  let f : Fin A.length → ℕ := A.get
  let g : Fin A.length → ℕ := fun i => B.get (Fin.cast hlen i)
  have hf : Function.Injective f := hA.injective_get
  have hg : Function.Injective g :=
    hB.injective_get.comp (Fin.cast_injective hlen)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, List.ext_getElem (by simpa using hlen) ?_⟩
  intro i hiA hiB
  have hi : i < A.length := by simpa using hiA
  have he := hσ ⟨i, hi⟩
  simpa [f, g, List.get_eq_getElem, List.getElem_map] using he

private theorem standard_word_decomp (m : ℕ) :
    List.range' 1 (m + 2) = (1 :: List.range' 2 m) ++ [m + 2] := by
  calc
    List.range' 1 (m + 2) = 1 :: List.range' 2 (m + 1) := by
      conv_lhs => rw [show m + 2 = (m + 1) + 1 by omega]
      simp only [List.range'_succ]
    _ = 1 :: (List.range' 2 m ++ [m + 2]) := by
      simpa [List.range'_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        congrArg (List.cons 1)
          (List.range'_append (s := 2) (m := m) (n := 1) (step := 1)).symm
    _ = (1 :: List.range' 2 m) ++ [m + 2] := rfl

/-- Every duplicate-free exterior word disjoint from the anchor `1` and the
fresh collapsed label `q` is the image of the standard consecutive labels
under an injective map on all of `ℕ`. -/
theorem exterior_label_injection (E : List ℕ) (hE : E.Nodup)
    (h1 : 1 ∉ E) (q : ℕ) (hq : q ∉ 1 :: E) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧ e 1 = 1 ∧
      e (E.length + 2) = q ∧ (List.range' 2 E.length).map e = E := by
  let A : List ℕ := List.range' 1 (E.length + 2)
  let B : List ℕ := (1 :: E) ++ [q]
  have hA : A.Nodup := by
    simpa [A] using (List.nodup_range' (s := 1) (n := E.length + 2))
  have hB : B.Nodup := by
    simp only [B, List.nodup_append, List.nodup_cons]
    refine ⟨⟨h1, hE⟩, by simp, ?_⟩
    intro x hx y hy
    have hyq : y = q := by simpa using hy
    subst y
    intro heq
    subst x
    exact hq hx
  have hlen : A.length = B.length := by simp [A, B]
  obtain ⟨σ, hmap⟩ := map_nodup_lists_by_permutation A B hA hB hlen
  have hword :
      (σ 1 :: (List.range' 2 E.length).map σ) ++ [σ (E.length + 2)] =
        (1 :: E) ++ [q] := by
    simpa [A, B, standard_word_decomp, List.map_append] using hmap
  have hprefix : σ 1 :: (List.range' 2 E.length).map σ = 1 :: E :=
    (List.append_inj hword (by simp)).1
  have hlast : [σ (E.length + 2)] = [q] :=
    (List.append_inj hword (by simp)).2
  refine ⟨σ, σ.injective, ?_, ?_, ?_⟩
  · exact (List.cons.inj hprefix).1
  · simpa using hlast
  · exact (List.cons.inj hprefix).2

end
end YMEYM.ExteriorLabelEquivalence185
