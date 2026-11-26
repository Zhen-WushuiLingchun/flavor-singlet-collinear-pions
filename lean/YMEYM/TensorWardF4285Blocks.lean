import YMEYM.TensorSpecialization281Rel
import YMEYM.TensorWardF4285Field
import YMEYM.TensorGenerators275
import YMEYM.TensorSeeds275
import YMEYM.TensorWardYM282Gauge
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/tensor-ward-f4-285/TensorWardF4285Blocks.lean`.
Original SHA-256 `f6cf9f61861ac4915b9025ec9b491fc0f44c42dccf0602395fccf39370b22769`. -/

set_option autoImplicit false

namespace YMEYM.TensorWardF4285

open Matrix YMEYM.TensorGenerators275 YMEYM.TensorWardYM282

structure Multilinear4 (R : Type*) {M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (g : M → M → M → M → N) : Prop where
  add1 : ∀ a a' b c d : M, g (a + a') b c d = g a b c d + g a' b c d
  smul1 : ∀ (r : R) (a b c d : M), g (r • a) b c d = r • g a b c d
  add2 : ∀ a b b' c d : M, g a (b + b') c d = g a b c d + g a b' c d
  smul2 : ∀ (r : R) (a b c d : M), g a (r • b) c d = r • g a b c d
  add3 : ∀ a b c c' d : M, g a b (c + c') d = g a b c d + g a b c' d
  smul3 : ∀ (r : R) (a b c d : M), g a b (r • c) d = r • g a b c d
  add4 : ∀ a b c d d' : M, g a b c (d + d') = g a b c d + g a b c d'
  smul4 : ∀ (r : R) (a b c d : M), g a b c (r • d) = r • g a b c d

namespace Multilinear4

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {g : M → M → M → M → N}

def hom2 (hg : Multilinear4 R g) (a c d : M) : M →+ N :=
  AddMonoidHom.mk' (fun b => g a b c d) fun b b' => hg.add2 a b b' c d

def hom3 (hg : Multilinear4 R g) (a b d : M) : M →+ N :=
  AddMonoidHom.mk' (fun c => g a b c d) fun c c' => hg.add3 a b c c' d

def hom4 (hg : Multilinear4 R g) (a b c : M) : M →+ N :=
  AddMonoidHom.mk' (fun d => g a b c d) fun d d' => hg.add4 a b c d d'

theorem zero2 (hg : Multilinear4 R g) (a c d : M) : g a 0 c d = 0 := map_zero (hg.hom2 a c d)

theorem zero3 (hg : Multilinear4 R g) (a b d : M) : g a b 0 d = 0 := map_zero (hg.hom3 a b d)

theorem zero4 (hg : Multilinear4 R g) (a b c : M) : g a b c 0 = 0 := map_zero (hg.hom4 a b c)

end Multilinear4

section Defs

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

end Defs

section Bookkeeping

variable {N : Type*} [AddCommGroup N]

theorem sum2_eq_range (u : List ℕ) (f : List ℕ → List ℕ → N) :
    sum2 u f = ((List.range (u.length - 1)).map fun k => f (u.take (k + 1)) (u.drop (k + 1))).sum := by
  unfold sum2 splits2
  rw [List.map_map]
  rfl

theorem list_sum_range_add_zero (F : ℕ → N) (m d : ℕ) (h0 : ∀ i, m ≤ i → i < m + d → F i = 0) :
    ((List.range (m + d)).map F).sum = ((List.range m).map F).sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append,
      ih fun i h1 h2 => h0 i h1 (by omega)]
    simp [h0 (m + d) (by omega) (by omega)]

theorem list_sum_range_eq (F : ℕ → N) (m : ℕ) : ((List.range m).map F).sum = ∑ i ∈ Finset.range m, F i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem comps_sum_succ (k : ℕ) (w : List ℕ) (h : List (List ℕ) → N) :
    ((compositions w.length (k + 2)).map fun c => h (blocksOf w c)).sum =
      sum2 w fun a r => ((compositions r.length (k + 1)).map fun c => h (a :: blocksOf r c)).sum := by
  rw [sum2_eq_range, compositions, list_sum_map_flatMap]
  have key : ∀ i : ℕ, (((compositions (w.length - (i + 1)) (k + 1)).map fun t => (i + 1) :: t).map
      fun c => h (blocksOf w c)).sum =
      ((compositions (w.drop (i + 1)).length (k + 1)).map
        fun c => h (w.take (i + 1) :: blocksOf (w.drop (i + 1)) c)).sum := by
    intro i
    rw [List.map_map, List.length_drop]
    rfl
  simp only [key]
  obtain ⟨d, hd⟩ : ∃ d, w.length - 1 = w.length + 1 - (k + 2) + d :=
    ⟨w.length - 1 - (w.length + 1 - (k + 2)), by omega⟩
  rw [hd, list_sum_range_add_zero]
  intro i h1 _
  rw [YMEYM.TensorSeeds275.compositions_eq_nil_of_lt (by rw [List.length_drop]; omega)]
  rfl

theorem comps_sum_one (w : List ℕ) (hw : w ≠ []) (h : List (List ℕ) → N) :
    ((compositions w.length 1).map fun c => h (blocksOf w c)).sum = h [w] := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [compositions]
  simp [hpos, blocksOf]

theorem length_rotateWord (w : List ℕ) (r : ℕ) : (rotateWord w r).length = w.length := by
  unfold rotateWord
  simp only [List.length_append, List.length_drop, List.length_take]
  omega

theorem rotateWord_perm (w : List ℕ) (r : ℕ) : (rotateWord w r).Perm w := by
  have h := @List.perm_append_comm _ (w.drop r) (w.take r)
  rwa [List.take_append_drop] at h

theorem rotateWord_shift {order : List ℕ} {r k : ℕ} (hr : r < order.length) (hk : k + 1 < order.length) :
    rotateWord order ((r + k + 1) % order.length) =
      (rotateWord order r).drop (k + 1) ++ (rotateWord order r).take (k + 1) := by
  have hpos : 0 < order.length := by omega
  rw [YMEYM.TensorSpecialization281.rotateWord_eq_rotate (Nat.mod_lt _ hpos).le, List.rotate_mod,
    YMEYM.TensorSpecialization281.rotateWord_eq_rotate hr.le,
    ← List.rotate_eq_drop_append_take (l := order.rotate r) (n := k + 1)
      (by rw [List.length_rotate]; omega),
    List.rotate_rotate, Nat.add_assoc]

theorem rot_sum2_swap (order : List ℕ) (f : List ℕ → List ℕ → N) :
    ((List.range order.length).map fun r => sum2 (rotateWord order r) f).sum =
      ((List.range order.length).map fun r => sum2 (rotateWord order r) fun x y => f y x).sum := by
  simp only [sum2_eq_range, length_rotateWord, list_sum_range_eq]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((x.1 + x.2 + 1) % order.length, order.length - 2 - x.2))
    (fun x => ((x.1 + x.2 + 1) % order.length, order.length - 2 - x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨Nat.mod_lt _ (by omega), by omega⟩
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨Nat.mod_lt _ (by omega), by omega⟩
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h
    obtain ⟨hr, hk⟩ := h
    refine Prod.ext ?_ ?_
    · show ((r + k + 1) % order.length + (order.length - 2 - k) + 1) % order.length = r
      rw [Nat.add_assoc, Nat.mod_add_mod, show r + k + 1 + (order.length - 2 - k + 1) = r + order.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · show order.length - 2 - (order.length - 2 - k) = k
      omega
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h
    obtain ⟨hr, hk⟩ := h
    refine Prod.ext ?_ ?_
    · show ((r + k + 1) % order.length + (order.length - 2 - k) + 1) % order.length = r
      rw [Nat.add_assoc, Nat.mod_add_mod, show r + k + 1 + (order.length - 2 - k + 1) = r + order.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · show order.length - 2 - (order.length - 2 - k) = k
      omega
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h
    obtain ⟨hr, hk⟩ := h
    show f ((rotateWord order r).take (k + 1)) ((rotateWord order r).drop (k + 1)) =
      f ((rotateWord order ((r + k + 1) % order.length)).drop (order.length - 2 - k + 1))
        ((rotateWord order ((r + k + 1) % order.length)).take (order.length - 2 - k + 1))
    have hlen : ((rotateWord order r).drop (k + 1)).length = order.length - 2 - k + 1 := by
      rw [List.length_drop, length_rotateWord]
      omega
    rw [rotateWord_shift hr (by omega), List.drop_left' hlen, List.take_left' hlen]

theorem fourBlockings_sum_eq (h : List (List ℕ) → N) (order : List ℕ) :
    ((fourBlockings order).map h).sum =
      ((List.range order.length).map fun r =>
        ((compositions (rotateWord order r).length 4).map fun c => h (blocksOf (rotateWord order r) c)).sum).sum := by
  unfold fourBlockings rotations
  rw [list_sum_map_flatMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_def, List.map_map, length_rotateWord]

end Bookkeeping

section Core

end Core

section Instance

variable {K σ : Type*} [Field K] [Fintype σ]

theorem t8_add1 (a a' b c d : Matrix σ σ K) : t8 (a + a') b c d = t8 a b c d + t8 a' b c d := by
  simp only [t8, Matrix.add_mul, Matrix.trace_add]
  ring

theorem t8_add2 (a b b' c d : Matrix σ σ K) : t8 a (b + b') c d = t8 a b c d + t8 a b' c d := by
  simp only [t8, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

theorem t8_add3 (a b c c' d : Matrix σ σ K) : t8 a b (c + c') d = t8 a b c d + t8 a b c' d := by
  simp only [t8, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

theorem t8_add4 (a b c d d' : Matrix σ σ K) : t8 a b c (d + d') = t8 a b c d + t8 a b c d' := by
  simp only [t8, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  ring

theorem t8_smul1 (r : K) (a b c d : Matrix σ σ K) : t8 (r • a) b c d = r • t8 a b c d := by
  simp only [t8, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

theorem t8_smul2 (r : K) (a b c d : Matrix σ σ K) : t8 a (r • b) c d = r • t8 a b c d := by
  simp only [t8, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

theorem t8_smul3 (r : K) (a b c d : Matrix σ σ K) : t8 a b (r • c) d = r • t8 a b c d := by
  simp only [t8, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

theorem t8_smul4 (r : K) (a b c d : Matrix σ σ K) : t8 a b c (r • d) = r • t8 a b c d := by
  simp only [t8, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

theorem t8_multilinear : Multilinear4 K (t8 : Matrix σ σ K → Matrix σ σ K → Matrix σ σ K → Matrix σ σ K → K) :=
  ⟨t8_add1, t8_smul1, t8_add2, t8_smul2, t8_add3, t8_smul3, t8_add4, t8_smul4⟩

end Instance

end YMEYM.TensorWardF4285

