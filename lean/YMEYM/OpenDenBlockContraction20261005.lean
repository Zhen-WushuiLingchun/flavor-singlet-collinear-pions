import YMEYM.WorldsheetGaugeChain20261005

/-! Arbitrary finite directed open-chain block contraction. The denominator
is the frozen openDen, not a new product defined by the answer. Both bridge
endpoints retain their actual finite-epsilon internal coordinates. -/

namespace YMEYM.OpenDenBlockContraction20261005

set_option autoImplicit false
noncomputable section
open YMEYM.WorldsheetPTBoundary20261005
open YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetGaugeChain20261005

section Ring
variable {R : Type*} [CommRing R]

theorem lastAt_append_singleton {A : Type*} (a b : A) (L : List A) :
    lastAt a (L ++ [b]) = b := by
  induction L generalizing a with
  | nil => rfl
  | cons x xs ih => simpa only [List.cons_append, lastAt] using ih x

theorem openDen_through_node (pre post : List R) (b : R) :
    openDen (pre ++ b :: post) = openDen (pre ++ [b]) * chainTail b post := by
  cases pre with
  | nil => simp [openDen, chainTail]
  | cons a L =>
    simp only [List.cons_append, openDen]
    rw [show L ++ b :: post = (L ++ [b]) ++ post by simp,
      chainTail_split, lastAt_append_singleton]

theorem openDen_block_split (pre B post : List R) (b : R) :
    openDen (pre ++ (b :: B) ++ post) =
      openDen (pre ++ [b]) * openDen (b :: B) * chainTail (lastAt b B) post := by
  rw [List.append_assoc, List.cons_append, openDen_through_node, chainTail_split]
  simp only [openDen, mul_assoc]

theorem chainTail_translate (c a : R) (B : List R) :
    chainTail (c + a) (B.map (fun u => c + u)) = chainTail a B := by
  induction B generalizing a with
  | nil => rfl
  | cons b B ih =>
    simp only [List.map_cons, chainTail, ih]
    congr 1
    ring

theorem chainTail_affine (epsilon c a : R) (B : List R) :
    chainTail (c + epsilon * a) (B.map (fun u => c + epsilon * u)) =
      epsilon ^ B.length * chainTail a B := by
  have hmap : B.map (fun u => c + epsilon * u) =
      (B.map (epsilon * ·)).map (c + ·) := by simp only [List.map_map, Function.comp_def]
  rw [hmap, chainTail_translate, chainTail_scale]

def clusteredBlock (epsilon c : R) (U : List R) : List R :=
  U.map (fun u => c + epsilon * u)

def regularBlockDen (epsilon c : R) (pre : List R) (b : R) (B post : List R) : R :=
  openDen (pre ++ [c + epsilon * b]) * openDen (b :: B) *
    chainTail (c + epsilon * lastAt b B) post

theorem openDen_clustered_block (epsilon c : R) (pre : List R) (b : R) (B post : List R) :
    openDen (pre ++ clusteredBlock epsilon c (b :: B) ++ post) =
      epsilon ^ B.length * regularBlockDen epsilon c pre b B post := by
  simp only [clusteredBlock, List.map_cons]
  rw [openDen_block_split]
  have hlast : lastAt (c + epsilon * b) (B.map (fun u => c + epsilon * u)) =
      c + epsilon * lastAt b B := lastAt_map (fun u => c + epsilon * u) b B
  rw [hlast]
  simp only [openDen, chainTail_affine]
  unfold regularBlockDen
  simp only [openDen]
  ring

theorem regularBlockDen_zero (c : R) (pre : List R) (b : R) (B post : List R) :
    regularBlockDen 0 c pre b B post =
      openDen (b :: B) * openDen (pre ++ [c] ++ post) := by
  simp only [regularBlockDen, zero_mul, add_zero]
  have hnode : openDen (pre ++ [c] ++ post) =
      openDen (pre ++ [c]) * chainTail c post := by
    simpa only [List.append_assoc, List.singleton_append] using openDen_through_node pre post c
  rw [hnode]
  ring

theorem regularBlockDen_whole_word (epsilon c b : R) (B : List R) :
    regularBlockDen epsilon c [] b B [] = openDen (b :: B) := by
  simp [regularBlockDen, openDen, chainTail]

theorem regularBlockDen_singleton (epsilon c : R) (pre post : List R) (b : R) :
    regularBlockDen epsilon c pre b [] post =
      openDen (pre ++ [c + epsilon * b] ++ post) := by
  simp only [regularBlockDen, openDen, chainTail, lastAt, mul_one,
    List.append_assoc, List.singleton_append]
  exact (openDen_through_node pre post (c + epsilon * b)).symm

theorem clustered_empty_block (epsilon c : R) (pre post : List R) :
    openDen (pre ++ clusteredBlock epsilon c [] ++ post) = openDen (pre ++ post) := by
  simp [clusteredBlock]

end Ring

section Field
variable {K : Type*} [Field K]

theorem clustered_openDen_ne_zero (epsilon c : K) (pre : List K) (b : K) (B post : List K)
    (hepsilon : epsilon ≠ 0) (hregular : regularBlockDen epsilon c pre b B post ≠ 0) :
    openDen (pre ++ clusteredBlock epsilon c (b :: B) ++ post) ≠ 0 := by
  rw [openDen_clustered_block]
  exact mul_ne_zero (pow_ne_zero _ hepsilon) hregular

theorem scaled_openPT_clustered_block (epsilon c : K) (pre : List K) (b : K) (B post : List K)
    (hepsilon : epsilon ≠ 0) (hregular : regularBlockDen epsilon c pre b B post ≠ 0) :
    openDen (pre ++ clusteredBlock epsilon c (b :: B) ++ post) ≠ 0 ∧
      epsilon ^ B.length * openPT (pre ++ clusteredBlock epsilon c (b :: B) ++ post) =
        (regularBlockDen epsilon c pre b B post)⁻¹ := by
  refine ⟨clustered_openDen_ne_zero epsilon c pre b B post hepsilon hregular, ?_⟩
  rw [openPT, openDen_clustered_block, mul_inv_rev]
  have hp := pow_ne_zero B.length hepsilon
  calc
    epsilon ^ B.length * ((regularBlockDen epsilon c pre b B post)⁻¹ *
        (epsilon ^ B.length)⁻¹) =
      (epsilon ^ B.length * (epsilon ^ B.length)⁻¹) *
        (regularBlockDen epsilon c pre b B post)⁻¹ := by ring
    _ = (regularBlockDen epsilon c pre b B post)⁻¹ := by rw [mul_inv_cancel₀ hp, one_mul]

theorem regularBlockDen_zero_ne_zero (c : K) (pre : List K) (b : K) (B post : List K)
    (hinternal : openDen (b :: B) ≠ 0)
    (hcontracted : openDen (pre ++ [c] ++ post) ≠ 0) :
    regularBlockDen 0 c pre b B post ≠ 0 := by
  rw [regularBlockDen_zero]
  exact mul_ne_zero hinternal hcontracted

theorem regularBlockDen_zero_inverse (c : K) (pre : List K) (b : K) (B post : List K)
    (hinternal : openDen (b :: B) ≠ 0)
    (hcontracted : openDen (pre ++ [c] ++ post) ≠ 0) :
    regularBlockDen 0 c pre b B post ≠ 0 ∧
      (regularBlockDen 0 c pre b B post)⁻¹ =
        openPT (b :: B) * openPT (pre ++ [c] ++ post) := by
  refine ⟨regularBlockDen_zero_ne_zero c pre b B post hinternal hcontracted, ?_⟩
  rw [regularBlockDen_zero, mul_inv_rev, openPT, openPT]
  ring

end Field
end
end YMEYM.OpenDenBlockContraction20261005
