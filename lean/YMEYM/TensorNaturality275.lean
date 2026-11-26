import YMEYM.TensorGenerators275

/-! Declaration-level pruned copy (声明级裁剪副本).
Original path `formal/continuations/tensor-generators-275/TensorNaturality275.lean`.
Original SHA-256 `d9e3cd9a3fea818a000b8c4ad645297974b255e99873358be28f5033d4c36643`. -/

set_option autoImplicit false

namespace YMEYM.TensorNaturality275

open Matrix YMEYM.TensorGenerators275

variable {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ]

omit [Fintype τ] in
theorem mulVec_list_sum {α : Type*} (M : Matrix τ σ K) (l : List α) (f : α → σ → K) :
    M *ᵥ (l.map f).sum = (l.map fun x => M *ᵥ f x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Matrix.mulVec_add, ih]

section Isometry

variable {G : Matrix σ σ K} {G' : Matrix τ τ K} {M : Matrix τ σ K}

theorem dot_map (hM : Mᵀ * G' * M = G) (a b : σ → K) : dot G' (M *ᵥ a) (M *ᵥ b) = dot G a b := by
  unfold dot
  conv_rhs => rw [← hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

omit [Fintype τ] in
theorem mom_map (p : ℕ → σ → K) (w : List ℕ) : mom (fun i => M *ᵥ p i) w = M *ᵥ mom p w := by
  induction w with
  | nil => simp [mom_nil]
  | cons a w ih => rw [mom_cons, mom_cons, ih, Matrix.mulVec_add]

theorem bin_map (hM : Mᵀ * G' * M = G) (a b pa pb : σ → K) :
    bin G' (M *ᵥ a) (M *ᵥ b) (M *ᵥ pa) (M *ᵥ pb) = M *ᵥ bin G a b pa pb := by
  simp only [bin, dot_map hM, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem tri_map (hM : Mᵀ * G' * M = G) (a b c : σ → K) :
    tri G' (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) = M *ᵥ tri G a b c := by
  simp only [tri, dot_map hM, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem numerWith_map (hM : Mᵀ * G' * M = G) (p : ℕ → σ → K) {J : List ℕ → σ → K}
    {J' : List ℕ → τ → K} (hJ : ∀ x, J' x = M *ᵥ J x) (w : List ℕ) :
    numerWith G' (fun i => M *ᵥ p i) J' w = M *ᵥ numerWith G p J w := by
  unfold numerWith
  rw [Matrix.mulVec_add, mulVec_list_sum, mulVec_list_sum]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro xy _
    rw [hJ, hJ, mom_map, mom_map, bin_map hM]
  · congr 1
    apply List.map_congr_left
    intro xyz _
    rw [hJ, hJ, hJ, tri_map hM]

theorem currentFuel_map (hM : Mᵀ * G' * M = G) (p e : ℕ → σ → K) :
    ∀ (n : ℕ) (w : List ℕ),
      currentFuel G' (fun i => M *ᵥ p i) (fun i => M *ᵥ e i) n w = M *ᵥ currentFuel G p e n w
  | 0, w => by simp [currentFuel]
  | n + 1, w => by
    rw [currentFuel, currentFuel]
    split_ifs
    · rfl
    · rw [numerWith_map hM p (currentFuel_map hM p e n), mom_map, dot_map hM, Matrix.mulVec_smul]

theorem current_map (hM : Mᵀ * G' * M = G) (p e : ℕ → σ → K) (w : List ℕ) :
    current G' (fun i => M *ᵥ p i) (fun i => M *ᵥ e i) w = M *ᵥ current G p e w :=
  currentFuel_map hM p e w.length w

theorem numer_map (hM : Mᵀ * G' * M = G) (p e : ℕ → σ → K) (w : List ℕ) :
    numer G' (fun i => M *ᵥ p i) (fun i => M *ᵥ e i) w = M *ᵥ numer G p e w :=
  numerWith_map hM p (current_map hM p e) w

theorem ymAmp_map (hM : Mᵀ * G' * M = G) (p e : ℕ → σ → K) (order : List ℕ) :
    ymAmp G' (fun i => M *ᵥ p i) (fun i => M *ᵥ e i) order = ymAmp G p e order := by
  rw [ymAmp_eq, ymAmp_eq, numer_map hM, dot_map hM]

end Isometry

section Slot

variable {ι : Type*} [Fintype ι]

def gram (G : Matrix σ σ K) (v : ι → σ → K) : Matrix ι ι K := Matrix.of fun u w => dot G (v u) (v w)

def slotMatrix (v : ι → σ → K) : Matrix σ ι K := Matrix.of fun μ u => v u μ

omit [Fintype ι] in
/-- The slot matrix is an isometry from the slot model to the configuration, for every family `v`. -/
theorem slotMatrix_isometry (G : Matrix σ σ K) (v : ι → σ → K) :
    (slotMatrix v)ᵀ * G * slotMatrix v = gram G v := by
  ext u w
  simp only [gram, slotMatrix, dot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

section GramEq

variable {σ' : Type*} [Fintype σ'] [DecidableEq ι] {G : Matrix σ σ K} {G' : Matrix σ' σ' K}
  {v : ι → σ → K} {v' : ι → σ' → K}

end GramEq

end Slot

end YMEYM.TensorNaturality275
