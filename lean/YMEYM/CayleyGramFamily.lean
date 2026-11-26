import YMEYM.GramSubsetArithmetic

/-! Explicit all-size endpoint bilinear forms and hard-subset norms. -/
set_option autoImplicit false
namespace YMEYM.CayleyGramFamily
noncomputable section
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairing (i j : ι) (v w : ι → ℚ) : ℚ :=
  (∑ k, v k) * (∑ k, w k) - ∑ k, v k * w k -
    ((Fintype.card ι : ℚ) * ((Fintype.card ι : ℚ)-1)/2) * (v i*w j+v j*w i)

def metric (i j : ι) : LinearMap.BilinForm ℚ (ι → ℚ) where
  toFun v :=
    { toFun := pairing i j v
      map_add' := by intro w z; simp [pairing, mul_add,Finset.sum_add_distrib]; ring
      map_smul' := by
        intro a w
        simp only [pairing,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm,mul_assoc,← Finset.mul_sum]
        ring }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro z
    change pairing i j (v+w) z = pairing i j v z + pairing i j w z
    simp [pairing,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro a v
    apply LinearMap.ext
    intro w
    change pairing i j (a • v) w = a * pairing i j v w
    simp only [pairing,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring

def mask (S : Finset ι) (k : ι) : ℚ := if k ∈ S then 1 else 0

theorem sum_mask (S : Finset ι) : ∑ k, mask S k = (S.card : ℚ) := by
  simp [mask]

theorem sum_mask_sq (S : Finset ι) : ∑ k, mask S k * mask S k = (S.card : ℚ) := by
  simpa [mask] using sum_mask S

theorem metric_apply (i j : ι) (v w : ι → ℚ) : metric i j v w = pairing i j v w := rfl

theorem hard_norm (i j : ι) (S : Finset ι) :
    metric i j (mask S) (mask S) =
      (S.card : ℚ)*((S.card : ℚ)-1) -
      (if i∈S ∧ j∈S then (Fintype.card ι : ℚ)*((Fintype.card ι : ℚ)-1) else 0) := by
  rw [metric_apply,pairing,sum_mask,sum_mask_sq]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [mask,hi,hj] <;> ring

theorem total_null (i j : ι) : metric i j (mask Finset.univ) (mask Finset.univ) = 0 := by
  rw [hard_norm]
  simp

theorem hard_norm_nonzero (i j : ι) (S : Finset ι)
    (hm : 2 ≤ S.card) (hproper : S.card < Fintype.card ι) :
    metric i j (mask S) (mask S) ≠ 0 := by
  rw [hard_norm]
  split_ifs
  · exact (GramSubsetArithmetic.hard_nonzero _ _ hm hproper).2
  · simpa using (GramSubsetArithmetic.hard_nonzero _ _ hm hproper).1

def half : ι → ℚ := -(1/2 : ℚ) • mask Finset.univ

theorem mask_total_pair (i j : ι) (S : Finset ι) :
    metric i j (mask S) (mask Finset.univ) =
      (S.card : ℚ) * ((Fintype.card ι : ℚ)-1) -
      ((Fintype.card ι : ℚ)*((Fintype.card ι : ℚ)-1)/2) *
        ((if i∈S then 1 else 0)+(if j∈S then 1 else 0)) := by
  rw [metric_apply,pairing,sum_mask,sum_mask]
  simp only [mask,Finset.mem_univ,if_true,mul_one,Finset.card_univ]
  have h := sum_mask S
  simp only [mask] at h
  rw [h]
  ring

theorem metric_symmetric (i j : ι) (v w : ι → ℚ) : metric i j v w = metric i j w v := by
  simp only [metric_apply,pairing]
  have h : (∑ k, v k*w k) = ∑ k, w k*v k := by
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [h]
  ring

theorem half_null (i j : ι) : metric i j half half = 0 := by
  simp [half,map_smul,LinearMap.smul_apply,total_null]

theorem half_norm (i j : ι) (S : Finset ι) :
    metric i j (mask S+half) (mask S+half) =
      -(S.card : ℚ)*((Fintype.card ι : ℚ)-S.card) +
      (if (i∈S ∧ j∉S) ∨ (i∉S ∧ j∈S) then
        (Fintype.card ι : ℚ)*((Fintype.card ι : ℚ)-1)/2 else 0) := by
  simp only [map_add,LinearMap.add_apply]
  rw [half_null,metric_symmetric i j half (mask S)]
  simp only [half,map_smul,smul_eq_mul]
  rw [hard_norm,mask_total_pair]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hi,hj] <;> ring

theorem half_norm_nonzero (i j : ι) (S : Finset ι) (hL : 3 ≤ Fintype.card ι)
    (hm : 0 < S.card) (hproper : S.card < Fintype.card ι) :
    metric i j (mask S+half) (mask S+half) ≠ 0 := by
  rw [half_norm]
  have h := GramSubsetArithmetic.cross_nonzero _ _ hL hm hproper
  split_ifs <;> intro hz
  · apply h.2; linarith
  · apply h.1; linarith

def basis (k : ι) : ι → ℚ := mask {k}

theorem basis_null (i j k : ι) (hij : i ≠ j) : metric i j (basis k) (basis k) = 0 := by
  rw [basis,hard_norm]
  have h : ¬(i∈({k} : Finset ι) ∧ j∈({k} : Finset ι)) := by
    simp only [Finset.mem_singleton]
    rintro ⟨rfl,rfl⟩
    exact hij rfl
  rw [if_neg h]
  simp

theorem sum_basis (S : Finset ι) : ∑ k∈S, basis k = mask S := by
  funext j
  simp [basis,mask,Finset.sum_apply]

theorem conserving : (∑ k : ι, basis k) + 2 • (half : ι → ℚ) = 0 := by
  rw [sum_basis]
  ext j
  simp [half]

end
end YMEYM.CayleyGramFamily
