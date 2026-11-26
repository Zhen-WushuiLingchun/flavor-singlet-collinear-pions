/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/interior-gram-cut-classification-20261003/FiniteEdgeGram20261003.lean`.
Original SHA-256 `25390f8211a21817ee53478bab503898d422bc2246d7e9a2efb09dc2aa6223f0`. -/
import Mathlib

/-! Primitive unordered-edge coordinates for a null conserving half-parent cut.
No momentum realization or channel nonvanishing is assumed in this module.
The normalization is x_ij = 2 B(p_i,p_j), D_U = C/4 - B_U/2. -/

set_option autoImplicit false

namespace YMEYM.FiniteEdgeGram20261003

noncomputable section

open scoped BigOperators

abbrev Edge (h : ℕ) := {ij : Fin h × Fin h // ij.1 < ij.2}

variable {h : ℕ} {K : Type*} [Field K]

def edgeCross (I : Finset (Fin h)) (i j : Fin h) : Prop :=
  (i ∈ I ∧ j ∉ I) ∨ (i ∉ I ∧ j ∈ I)

def crossPair (I : Finset (Fin h)) (i j : Fin h) : K := by
  classical
  exact if edgeCross I i j then 1 else 0

def hardPair (U : Finset (Fin h)) (i j : Fin h) : K :=
  if i ∈ U ∧ j ∈ U then 1 else 0

def totalCoeff (h : ℕ) : Edge h → K := fun _ => 1

def crossCoeff (I : Finset (Fin h)) : Edge h → K :=
  fun e => crossPair I e.1.1 e.1.2

def hardCoeff (U : Finset (Fin h)) : Edge h → K :=
  fun e => hardPair U e.1.1 e.1.2

def halfCoeff (U : Finset (Fin h)) : Edge h → K :=
  (1 / 4 : K) • totalCoeff h - (1 / 2 : K) • crossCoeff U

def totalMass (x : Edge h → K) : K := ∑ e, x e

def crossMass (I : Finset (Fin h)) (x : Edge h → K) : K :=
  ∑ e, crossCoeff I e * x e

def hardMass (U : Finset (Fin h)) (x : Edge h → K) : K :=
  ∑ e, hardCoeff U e * x e

def halfMass (U : Finset (Fin h)) (x : Edge h → K) : K :=
  totalMass x / 4 - crossMass U x / 2

def cutSpan (I : Finset (Fin h)) : Submodule K (Edge h → K) :=
  Submodule.span K ({totalCoeff h, crossCoeff I} : Set (Edge h → K))

theorem edgeCross_swap (I : Finset (Fin h)) (i j : Fin h) :
    edgeCross I i j ↔ edgeCross I j i := by
  unfold edgeCross
  tauto

theorem crossPair_swap (I : Finset (Fin h)) (i j : Fin h) :
    crossPair (K := K) I i j = crossPair I j i := by
  simp [crossPair, edgeCross, and_comm, or_comm]

theorem hardPair_swap (U : Finset (Fin h)) (i j : Fin h) :
    hardPair (K := K) U i j = hardPair U j i := by
  simp [hardPair, and_comm]

theorem crossPair_zero_or_one (I : Finset (Fin h)) (i j : Fin h) :
    crossPair (K := K) I i j = 0 ∨ crossPair (K := K) I i j = 1 := by
  unfold crossPair
  split_ifs <;> simp

theorem hardPair_zero_or_one (U : Finset (Fin h)) (i j : Fin h) :
    hardPair (K := K) U i j = 0 ∨ hardPair (K := K) U i j = 1 := by
  unfold hardPair
  split_ifs <;> simp

theorem crossPair_eq_zero_iff (I : Finset (Fin h)) (i j : Fin h) :
    crossPair (K := K) I i j = 0 ↔ (i ∈ I ↔ j ∈ I) := by
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [crossPair, edgeCross, hi, hj]

theorem crossPair_eq_one_iff (I : Finset (Fin h)) (i j : Fin h) :
    crossPair (K := K) I i j = 1 ↔ edgeCross I i j := by
  by_cases hc : edgeCross I i j <;> simp [crossPair, hc]

theorem hardPair_eq_one_iff (U : Finset (Fin h)) (i j : Fin h) :
    hardPair (K := K) U i j = 1 ↔ i ∈ U ∧ j ∈ U := by
  by_cases hc : i ∈ U ∧ j ∈ U <;> simp [hardPair, hc]

theorem crossPair_triangle {U : Finset (Fin h)} {i j : Fin h}
    (hij : edgeCross U i j) (k : Fin h) :
    crossPair (K := K) U i k ≠ crossPair U j k := by
  rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · by_cases hk : k ∈ U <;> simp [crossPair, edgeCross, hi, hj, hk]
  · by_cases hk : k ∈ U <;> simp [crossPair, edgeCross, hi, hj, hk]

theorem crossCoeff_compl (I : Finset (Fin h)) :
    crossCoeff (K := K) Iᶜ = crossCoeff I := by
  funext e
  by_cases hi : e.1.1 ∈ I <;> by_cases hj : e.1.2 ∈ I <;>
    simp [crossCoeff, crossPair, edgeCross, hi, hj]

theorem totalCoeff_mem_cutSpan (I : Finset (Fin h)) :
    totalCoeff (K := K) h ∈ cutSpan I := Submodule.subset_span (by simp)

theorem crossCoeff_mem_cutSpan (I : Finset (Fin h)) :
    crossCoeff (K := K) I ∈ cutSpan I := Submodule.subset_span (by simp)

theorem mem_cutSpan_iff (I : Finset (Fin h)) (f : Edge h → K) :
    f ∈ cutSpan I ↔ ∃ a b : K, a • totalCoeff h + b • crossCoeff I = f := by
  exact Submodule.mem_span_pair

/-- An edge-vector equality is tested on both orientations of distinct labels. -/
theorem pair_equation_of_mem {I : Finset (Fin h)} {F : Fin h → Fin h → K}
    (hF : ∀ i j, F i j = F j i)
    (hf : (fun e : Edge h => F e.1.1 e.1.2) ∈ cutSpan I) :
    ∃ a b : K, ∀ i j : Fin h, i ≠ j → F i j = a + b * crossPair I i j := by
  obtain ⟨a, b, he⟩ := (mem_cutSpan_iff I _).mp hf
  refine ⟨a, b, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh := congrFun he ⟨(i, j), hlt⟩
    simpa [totalCoeff, crossCoeff, Pi.smul_apply, smul_eq_mul] using hh.symm
  · have hh := congrFun he ⟨(j, i), hgt⟩
    simpa [totalCoeff, crossCoeff, Pi.smul_apply, smul_eq_mul, hF j i,
      crossPair_swap I j i] using hh.symm

theorem partner_of_two_le_card (S : Finset (Fin h)) (hS : 2 ≤ S.card) (i : Fin h) :
    ∃ j ∈ S, i ≠ j := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  by_cases he : a = i
  · subst a
    exact ⟨b, hb, hab⟩
  · exact ⟨a, ha, Ne.symm he⟩

theorem ne_univ_of_card_lt (U : Finset (Fin h)) (hU : U.card < h) :
    U ≠ Finset.univ := by
  intro he
  simp [he] at hU

section CharacteristicZero

variable [CharZero K]

theorem crossCoeff_from_half (U : Finset (Fin h)) :
    crossCoeff (K := K) U = (1 / 2 : K) • totalCoeff h - (2 : K) • halfCoeff U := by
  funext e
  simp only [halfCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, totalCoeff]
  ring

theorem halfCoeff_mem_iff_crossCoeff_mem (I U : Finset (Fin h)) :
    halfCoeff (K := K) U ∈ cutSpan I ↔ crossCoeff (K := K) U ∈ cutSpan I := by
  constructor
  · intro hh
    rw [crossCoeff_from_half U]
    exact (cutSpan (K := K) I).sub_mem
      ((cutSpan (K := K) I).smul_mem (1 / 2 : K) (totalCoeff_mem_cutSpan (K := K) I))
      ((cutSpan (K := K) I).smul_mem (2 : K) hh)
  · intro hc
    change ((1 / 4 : K) • totalCoeff h - (1 / 2 : K) • crossCoeff U) ∈ cutSpan I
    exact (cutSpan (K := K) I).sub_mem
      ((cutSpan (K := K) I).smul_mem (1 / 4 : K) (totalCoeff_mem_cutSpan (K := K) I))
      ((cutSpan (K := K) I).smul_mem (1 / 2 : K) hc)

theorem eval_halfCoeff (U : Finset (Fin h)) (x : Edge h → K) :
    (∑ e, halfCoeff U e * x e) = halfMass U x := by
  simp only [halfCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, totalCoeff,
    sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, halfMass,
    totalMass, crossMass, div_eq_mul_inv]
  ring

end CharacteristicZero

end

end YMEYM.FiniteEdgeGram20261003
