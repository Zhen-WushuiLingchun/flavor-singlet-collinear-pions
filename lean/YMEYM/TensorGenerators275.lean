import Mathlib

/-! Declaration-level pruned copy (声明级裁剪副本).
Original path `formal/continuations/tensor-generators-275/TensorGenerators275.lean`.
Original SHA-256 `b283290daf7863492e56039a67744713c4ad3bd1eb0c567c39444db16353d93f`. -/

set_option autoImplicit false

namespace YMEYM.TensorGenerators275

open Matrix

variable {K σ : Type*} [Field K] [Fintype σ]

def dot (G : Matrix σ σ K) (a b : σ → K) : K := a ⬝ᵥ (G *ᵥ b)

def mom (p : ℕ → σ → K) (w : List ℕ) : σ → K := (w.map p).sum

def wedge (a b : σ → K) : Matrix σ σ K := vecMulVec a b - vecMulVec b a

def bin (G : Matrix σ σ K) (a b pa pb : σ → K) : σ → K :=
  dot G a b • (pa - pb) + (2 * dot G a pb) • b - (2 * dot G b pa) • a

def tri (G : Matrix σ σ K) (a b c : σ → K) : σ → K :=
  (2 * dot G a c) • b - dot G a b • c - dot G b c • a

def splits2 (w : List ℕ) : List (List ℕ × List ℕ) :=
  (List.range (w.length - 1)).map fun j => (w.take (j + 1), w.drop (j + 1))

def splits3 (w : List ℕ) : List (List ℕ × List ℕ × List ℕ) :=
  (splits2 w).flatMap fun xr => (splits2 xr.2).map fun yz => (xr.1, yz.1, yz.2)

def numerWith (G : Matrix σ σ K) (p : ℕ → σ → K) (J : List ℕ → σ → K) (w : List ℕ) : σ → K :=
  ((splits2 w).map fun xy => bin G (J xy.1) (J xy.2) (mom p xy.1) (mom p xy.2)).sum
    + ((splits3 w).map fun xyz => tri G (J xyz.1) (J xyz.2.1) (J xyz.2.2)).sum

def currentFuel (G : Matrix σ σ K) (p e : ℕ → σ → K) : ℕ → List ℕ → σ → K
  | 0, _ => 0
  | n + 1, w =>
    if w.length = 1 then e (w.headD 0)
    else (dot G (mom p w) (mom p w))⁻¹ • numerWith G p (currentFuel G p e n) w

def current (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) : σ → K :=
  currentFuel G p e w.length w

def numer (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) : σ → K :=
  numerWith G p (current G p e) w

def fieldRaw (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) : Matrix σ σ K :=
  wedge (mom p w) (current G p e w)
    - ((splits2 w).map fun xy => wedge (current G p e xy.1) (current G p e xy.2)).sum

def field (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) : Matrix σ σ K :=
  fieldRaw G p e w * G

def t8 (a b c d : Matrix σ σ K) : K :=
  8 * trace (a * b * c * d + a * c * b * d + a * c * d * b)
    - 2 * (trace (a * b) * trace (c * d) + trace (a * c) * trace (b * d) + trace (a * d) * trace (b * c))

def t8F (F : Fin 4 → Matrix σ σ K) : K := t8 (F 0) (F 1) (F 2) (F 3)

def rotateWord (w : List ℕ) (r : ℕ) : List ℕ := w.drop r ++ w.take r

def rotations (w : List ℕ) : List (List ℕ) := (List.range w.length).map (rotateWord w)

def compositions : ℕ → ℕ → List (List ℕ)
  | _, 0 => []
  | n, 1 => if 0 < n then [[n]] else []
  | n, k + 2 => (List.range (n + 1 - (k + 2))).flatMap fun j =>
      (compositions (n - (j + 1)) (k + 1)).map fun t => (j + 1) :: t

def blocksOf : List ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | w, s :: ss => w.take s :: blocksOf (w.drop s) ss

def fourBlockings (order : List ℕ) : List (List (List ℕ)) :=
  (rotations order).flatMap fun w => (compositions order.length 4).map (blocksOf w)

def blockAt (bs : List (List ℕ)) (j : Fin 4) : List ℕ := bs.getD j []

def blockFields (G : Matrix σ σ K) (p e : ℕ → σ → K) (bs : List (List ℕ)) : Fin 4 → Matrix σ σ K :=
  fun j => field G p e (blockAt bs j)

def ymAmp (G : Matrix σ σ K) (p e : ℕ → σ → K) (order : List ℕ) : K :=
  dot G (numer G p e order.dropLast) (e (order.getLastD 0))

def f4Amp (G : Matrix σ σ K) (p e : ℕ → σ → K) (order : List ℕ) : K :=
  ((fourBlockings order).map fun bs => t8F (blockFields G p e bs) / 4).sum

theorem dot_add_left (G : Matrix σ σ K) (a b c : σ → K) : dot G (a + b) c = dot G a c + dot G b c := by
  simp [dot, add_dotProduct]

theorem dot_add_right (G : Matrix σ σ K) (a b c : σ → K) : dot G a (b + c) = dot G a b + dot G a c := by
  simp [dot, Matrix.mulVec_add, dotProduct_add]

theorem dot_sub_left (G : Matrix σ σ K) (a b c : σ → K) : dot G (a - b) c = dot G a c - dot G b c := by
  simp [dot, sub_dotProduct]

theorem dot_sub_right (G : Matrix σ σ K) (a b c : σ → K) : dot G a (b - c) = dot G a b - dot G a c := by
  simp [dot, Matrix.mulVec_sub, dotProduct_sub]

theorem dot_neg_left (G : Matrix σ σ K) (a b : σ → K) : dot G (-a) b = -dot G a b := by
  simp [dot, neg_dotProduct]

theorem dot_neg_right (G : Matrix σ σ K) (a b : σ → K) : dot G a (-b) = -dot G a b := by
  simp [dot, Matrix.mulVec_neg, dotProduct_neg]

theorem dot_smul_left (G : Matrix σ σ K) (c : K) (a b : σ → K) : dot G (c • a) b = c * dot G a b := by
  simp [dot, smul_dotProduct]

theorem dot_smul_right (G : Matrix σ σ K) (c : K) (a b : σ → K) : dot G a (c • b) = c * dot G a b := by
  simp [dot, Matrix.mulVec_smul, dotProduct_smul]

theorem dot_zero_left (G : Matrix σ σ K) (b : σ → K) : dot G 0 b = 0 := by
  simp [dot]

theorem dot_zero_right (G : Matrix σ σ K) (a : σ → K) : dot G a 0 = 0 := by
  simp [dot]

theorem dot_comm {G : Matrix σ σ K} (hG : G.IsSymm) (a b : σ → K) : dot G a b = dot G b a := by
  unfold dot
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.eq, dotProduct_comm]

theorem mem_splits2 {w : List ℕ} {xy : List ℕ × List ℕ} :
    xy ∈ splits2 w ↔ xy.1 ++ xy.2 = w ∧ xy.1 ≠ [] ∧ xy.2 ≠ [] := by
  obtain ⟨x, y⟩ := xy
  simp only [splits2, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    refine ⟨List.take_append_drop _ _, ?_, ?_⟩
    · intro h
      rw [List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · subst h; simp at hj
    · intro h
      rw [List.drop_eq_nil_iff] at h
      omega
  · rintro ⟨rfl, hx, hy⟩
    have hx' := List.length_pos_of_ne_nil hx
    have hy' := List.length_pos_of_ne_nil hy
    refine ⟨x.length - 1, ?_, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · rw [Nat.sub_add_cancel hx']; simp
    · rw [Nat.sub_add_cancel hx']; simp

theorem mem_splits3 {w : List ℕ} {xyz : List ℕ × List ℕ × List ℕ} :
    xyz ∈ splits3 w ↔
      xyz.1 ++ xyz.2.1 ++ xyz.2.2 = w ∧ xyz.1 ≠ [] ∧ xyz.2.1 ≠ [] ∧ xyz.2.2 ≠ [] := by
  obtain ⟨x, y, z⟩ := xyz
  simp only [splits3, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨x', r⟩, hxr, ⟨y', z'⟩, hyz, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    obtain ⟨h1, h2, h3⟩ := mem_splits2.1 hxr
    obtain ⟨h4, h5, h6⟩ := mem_splits2.1 hyz
    simp only at h1 h2 h3 h4 h5 h6
    subst h1 h4
    exact ⟨by simp, h2, h5, h6⟩
  · rintro ⟨rfl, hx, hy, hz⟩
    refine ⟨(x, y ++ z), mem_splits2.2 ⟨by simp, hx, by simp [hy]⟩, (y, z),
      mem_splits2.2 ⟨rfl, hy, hz⟩, rfl⟩

theorem length_lt_of_mem_splits2 {w : List ℕ} {xy : List ℕ × List ℕ} (h : xy ∈ splits2 w) :
    xy.1.length < w.length ∧ xy.2.length < w.length := by
  obtain ⟨hcat, hx, hy⟩ := mem_splits2.1 h
  have hx' := List.length_pos_of_ne_nil hx
  have hy' := List.length_pos_of_ne_nil hy
  rw [← hcat, List.length_append]
  omega

theorem length_lt_of_mem_splits3 {w : List ℕ} {xyz : List ℕ × List ℕ × List ℕ} (h : xyz ∈ splits3 w) :
    xyz.1.length < w.length ∧ xyz.2.1.length < w.length ∧ xyz.2.2.length < w.length := by
  obtain ⟨hcat, hx, hy, hz⟩ := mem_splits3.1 h
  have hx' := List.length_pos_of_ne_nil hx
  have hy' := List.length_pos_of_ne_nil hy
  have hz' := List.length_pos_of_ne_nil hz
  rw [← hcat, List.length_append, List.length_append]
  omega

theorem splits2_nil : splits2 [] = [] := rfl

theorem splits2_singleton (i : ℕ) : splits2 [i] = [] := rfl

theorem splits2_pair (i j : ℕ) : splits2 [i, j] = [([i], [j])] := rfl

theorem splits3_nil : splits3 [] = [] := rfl

theorem splits3_singleton (i : ℕ) : splits3 [i] = [] := rfl

theorem splits3_pair (i j : ℕ) : splits3 [i, j] = [] := rfl

section MomLemmas

omit [Fintype σ]

theorem mom_nil (p : ℕ → σ → K) : mom p [] = 0 := rfl

theorem mom_cons (p : ℕ → σ → K) (i : ℕ) (w : List ℕ) : mom p (i :: w) = p i + mom p w := by
  simp [mom]

theorem mom_singleton (p : ℕ → σ → K) (i : ℕ) : mom p [i] = p i := by
  simp [mom]

theorem mom_append (p : ℕ → σ → K) (w v : List ℕ) : mom p (w ++ v) = mom p w + mom p v := by
  simp [mom]

end MomLemmas

theorem numerWith_congr (G : Matrix σ σ K) (p : ℕ → σ → K) {J J' : List ℕ → σ → K} {w : List ℕ}
    (h : ∀ x : List ℕ, x ≠ [] → x.length < w.length → J x = J' x) :
    numerWith G p J w = numerWith G p J' w := by
  unfold numerWith
  congr 1
  · congr 1
    apply List.map_congr_left
    intro xy hxy
    obtain ⟨_, hx, hy⟩ := mem_splits2.1 hxy
    obtain ⟨h1, h2⟩ := length_lt_of_mem_splits2 hxy
    rw [h _ hx h1, h _ hy h2]
  · congr 1
    apply List.map_congr_left
    intro xyz hxyz
    obtain ⟨_, hx, hy, hz⟩ := mem_splits3.1 hxyz
    obtain ⟨h1, h2, h3⟩ := length_lt_of_mem_splits3 hxyz
    rw [h _ hx h1, h _ hy h2, h _ hz h3]

theorem currentFuel_succ (G : Matrix σ σ K) (p e : ℕ → σ → K) :
    ∀ (n : ℕ) (w : List ℕ), w ≠ [] → w.length ≤ n →
      currentFuel G p e (n + 1) w = currentFuel G p e n w
  | 0, w, hw, hn => by
    exact absurd (List.length_pos_of_ne_nil hw) (by omega)
  | n + 1, w, hw, hn => by
    rw [currentFuel, currentFuel]
    split_ifs with h1
    · rfl
    · congr 1
      apply numerWith_congr
      intro x hx hlt
      exact currentFuel_succ G p e n x hx (by omega)

theorem currentFuel_eq_current (G : Matrix σ σ K) (p e : ℕ → σ → K) {w : List ℕ} (hw : w ≠ []) :
    ∀ {n : ℕ}, w.length ≤ n → currentFuel G p e n w = current G p e w
  | 0, hn => absurd (List.length_pos_of_ne_nil hw) (by omega)
  | n + 1, hn => by
    rcases Nat.lt_or_ge n w.length with h | h
    · have : w.length = n + 1 := by omega
      unfold current
      rw [this]
    · rw [currentFuel_succ G p e n w hw h, currentFuel_eq_current G p e hw h]

theorem current_nil (G : Matrix σ σ K) (p e : ℕ → σ → K) : current G p e [] = 0 := rfl

theorem current_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (i : ℕ) :
    current G p e [i] = e i := rfl

theorem current_of_two_le (G : Matrix σ σ K) (p e : ℕ → σ → K) {w : List ℕ} (hw : 2 ≤ w.length) :
    current G p e w = (dot G (mom p w) (mom p w))⁻¹ • numer G p e w := by
  obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := ⟨w.length - 1, by omega⟩
  have hne : w ≠ [] := by
    rintro rfl
    simp at hw
  unfold current
  rw [hn, currentFuel]
  split_ifs with h1
  · omega
  congr 1
  unfold numer
  apply numerWith_congr
  intro x hx hlt
  exact currentFuel_eq_current G p e hx (by omega)

theorem mul_current_of_two_le (G : Matrix σ σ K) (p e : ℕ → σ → K) {w : List ℕ} (hw : 2 ≤ w.length)
    (hden : dot G (mom p w) (mom p w) ≠ 0) :
    dot G (mom p w) (mom p w) • current G p e w = numer G p e w := by
  rw [current_of_two_le G p e hw, smul_smul, mul_inv_cancel₀ hden, one_smul]

theorem numer_eq (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) :
    numer G p e w =
      ((splits2 w).map fun xy =>
          bin G (current G p e xy.1) (current G p e xy.2) (mom p xy.1) (mom p xy.2)).sum
        + ((splits3 w).map fun xyz =>
          tri G (current G p e xyz.1) (current G p e xyz.2.1) (current G p e xyz.2.2)).sum := rfl

theorem ymAmp_eq (G : Matrix σ σ K) (p e : ℕ → σ → K) (order : List ℕ) :
    ymAmp G p e order = dot G (numer G p e order.dropLast) (e (order.getLastD 0)) := rfl

theorem numer_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (i : ℕ) : numer G p e [i] = 0 := by
  simp [numer, numerWith, splits2_singleton, splits3_singleton]

theorem numer_pair (G : Matrix σ σ K) (p e : ℕ → σ → K) (i j : ℕ) :
    numer G p e [i, j] = bin G (e i) (e j) (p i) (p j) := by
  simp [numer, numerWith, splits2_pair, splits3_pair, current_singleton, mom_singleton]

theorem ymAmp_append_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) (l : ℕ) :
    ymAmp G p e (w ++ [l]) = dot G (numer G p e w) (e l) := by
  simp [ymAmp]

/- Declaration-level migration from `formal/continuations/tensor-generators-275/TensorGenerators275.lean`.
Original SHA-256 `b283290daf7863492e56039a67744713c4ad3bd1eb0c567c39444db16353d93f`. -/

def Pdisk (r : ℕ) (p : ℕ → σ → K) : σ → K := -((List.range' 1 r).map p).sum

def splitMom (r : ℕ) (p : ℕ → σ → K) (P : σ → K) : ℕ → σ → K :=
  fun i => if i = r + 1 ∨ i = r + 2 then (2 : K)⁻¹ • P else p i

theorem fieldRaw_eq (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) :
    fieldRaw G p e w =
      wedge (mom p w) (current G p e w)
        - ((splits2 w).map fun xy => wedge (current G p e xy.1) (current G p e xy.2)).sum := rfl

theorem field_eq (G : Matrix σ σ K) (p e : ℕ → σ → K) (w : List ℕ) :
    field G p e w = fieldRaw G p e w * G := rfl

theorem fieldRaw_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (i : ℕ) :
    fieldRaw G p e [i] = wedge (p i) (e i) := by
  simp [fieldRaw, splits2_singleton, current_singleton, mom_singleton]

theorem field_singleton (G : Matrix σ σ K) (p e : ℕ → σ → K) (i : ℕ) :
    field G p e [i] = wedge (p i) (e i) * G := by
  rw [field, fieldRaw_singleton]

end YMEYM.TensorGenerators275
