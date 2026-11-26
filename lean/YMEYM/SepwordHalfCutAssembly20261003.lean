import YMEYM.ActualVectorCutLocal

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/sepword-half-cut-assembly-20261003/SepwordHalfCutAssembly20261003.lean`.
Original SHA-256 `94cc583c0ee84480432be67a89cb3238477dcf2499527540d370f89c4497ea58`. -/

set_option autoImplicit false

namespace YMEYM.SepwordHalfCutAssembly20261003

open YMEYM.TensorGenerators275 YMEYM.TensorSpecialization281 LocalSpec

noncomputable section

def parentSide (W : List ℕ) (parent i : ℕ) : List ℕ :=
  W.take i ++ [parent] ++ W.drop i

@[simp] theorem parentSide_length (W : List ℕ) (parent i : ℕ) :
    (parentSide W parent i).length = W.length + 1 := by
  simp [parentSide, List.length_take, List.length_drop]
  omega

theorem parentSide_perm (W : List ℕ) (parent i : ℕ) :
    (parentSide W parent i).Perm (parent :: W) := by
  simpa only [parentSide, List.append_assoc, List.singleton_append, List.take_append_drop] using
    (List.perm_middle : (W.take i ++ parent :: W.drop i).Perm
      (parent :: (W.take i ++ W.drop i)))

theorem mom_parentSide {K σ : Type*} [Field K] (p : ℕ → σ → K)
    (W : List ℕ) (parent i : ℕ) :
    mom p (parentSide W parent i) = p parent + mom p W := by
  unfold mom
  rw [((parentSide_perm W parent i).map p).sum_eq]
  rfl

variable {A F K σ : Type*} [CommRing A] [Field F] [Field K] [Fintype σ]
  {S : LocalSpec A F K} {GF : Matrix σ σ F} {GK : Matrix σ σ K}
  {pF eF : ℕ → σ → F} {pK eK : ℕ → σ → K}

theorem rel_nonzero_generic {x : F} {y : K} (h : S.Rel x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact ((S.hunit a hy).map S.iota).ne_zero

end

end YMEYM.SepwordHalfCutAssembly20261003

