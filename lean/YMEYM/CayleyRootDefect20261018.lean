import YMEYM.CayleyShuffleReverse

/-! The Cayley Maurer--Cartan divergence with its amputated root defect.
Unlike the predecessor EOM theorem, this statement never requires the root
mass to be nonzero.  Every proper odd propagator is retained explicitly.
This is an actual current identity, not a hypothesis about a target amplitude. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018

open CayleyTrees CayleyRowIdentity CayleyShuffleSplits CayleyShuffleReverse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

def ProperOddReg (w : List V) : Prop :=
  ∀ c : List V, c <:+: w → c.length < w.length →
    c.length % 2 = 1 → 3 ≤ c.length → prop B c ≠ 0

theorem ProperOddReg.infix {w c : List V} (h : ProperOddReg B w)
    (hc : c <:+: w) (hlt : c.length < w.length) : OddReg B c := by
  intro d hd ho h3
  exact h d (hd.trans hc) (lt_of_le_of_lt hd.length_le hlt) ho h3

theorem odd_vertex_sum_defect {w : List V} (hw : w.length % 2 = 1) :
    ((cOS w).map fun p => wt B p * B (oddSum p) (oddSum p)).sum =
      curr B w * prop B w + numer B w := by
  rw [sum_cOS_odd hw]
  have h1 : wt B [w] * B (oddSum [w]) (oddSum [w]) = curr B w * prop B w := by
    simp [wt, oddSum, alt, prop, total]
  have h2 : ((oddSplits w).map fun p => wt B p * B (oddSum p) (oddSum p)).sum =
      numer B w := by
    rw [numer_eq]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have ho := odd_card_of_mem_oddSplits hp
    rw [wt, vertex, show (p.length - 1) / 2 = p.length / 2 by
      obtain ⟨k, hk⟩ := ho; omega]
    ring
  rw [h1, h2]

theorem even_vertex_sum_zero_proper {w : List V} (hw : w.length % 2 = 1)
    (hnull : ∀ x ∈ w, B x x = 0) (hreg : ProperOddReg B w) :
    ((cOS w).map fun p => wt B p * B (evenSum p) (evenSum p)).sum = 0 := by
  have hne : w ≠ [] := by rintro rfl; simp at hw
  rw [sum_cOS_lastBlock hne]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hz
  have hab' : ab.1 ++ ab.2 = w := mem_cuts.mp hab
  by_cases hv : ab.2.length % 2 = 1
  · rw [if_pos hv]
    have hc : ab.1.length % 2 = 0 := by
      have := congrArg List.length hab'
      rw [List.length_append] at this
      omega
    have key : ∀ q ∈ cOS ab.1,
        wt B (q ++ [ab.2]) * B (evenSum (q ++ [ab.2])) (evenSum (q ++ [ab.2])) =
          curr B ab.2 * (wt B q * B (evenSum q) (evenSum q)) := by
      intro q hq
      have hq' := (length_mod_two_of_mem_cOS hq).trans hc
      rw [evenSum_concat_even hq', wt_concat, wt,
        show (q.length + 1) / 2 = q.length / 2 by omega]
      ring
    have hlt : ab.1.length < w.length := by
      have := congrArg List.length hab'
      rw [List.length_append] at this
      omega
    rw [List.map_congr_left key, List.sum_map_mul_left,
      E_evenSum_of_even B hc
        (fun x hx => hnull x (hab' ▸ List.mem_append_left _ hx))
        (hreg.infix B ⟨[], ab.2, by simpa using hab'⟩ hlt), mul_zero]
  · rw [if_neg hv]

/-- The complete root EOM residual. No regularity of the root itself. -/
theorem cayley_maurer_root_defect (hsymm : ∀ v w, B v w = B w v)
    {w : List V} (hw : w.length % 2 = 1)
    (hnull : ∀ x ∈ w, B x x = 0) (hreg : ProperOddReg B w) :
    B (total w) (lvec B w) = 2 * (prop B w * curr B w + numer B w) := by
  have hE := odd_vertex_sum_defect B hw
  have hE' := even_vertex_sum_zero_proper B hw hnull hreg
  have hexp : ∀ p ∈ cOS w, wt B p * B (evenSum p) (evenSum p) =
      wt B p * prop B w - 2 * (wt B p * B (total w) (oddSum p)) +
        wt B p * B (oddSum p) (oddSum p) := by
    intro p hp
    rw [evenSum, flatten_of_mem_cOS hp, prop]
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsymm (oddSum p) (total w)]
    ring
  rw [List.map_congr_left hexp, sum_map_add, sum_map_sub, hE,
    List.sum_map_mul_right, List.sum_map_mul_left, ← phi] at hE'
  have hphi : B (total w) (phiVec B w) =
      ((cOS w).map fun p => wt B p * B (total w) (oddSum p)).sum := by
    rw [phiVec, B_sum_right]
    simp only [map_smul, smul_eq_mul]
  rw [lvec_eq]
  simp only [map_sub, map_smul, smul_eq_mul]
  rw [← prop]
  linear_combination -2 * hE' + 4 * hphi

/-- In particular a null root retains the actual amputated numerator. -/
theorem cayley_maurer_null_root (hsymm : ∀ v w, B v w = B w v)
    {w : List V} (hw : w.length % 2 = 1)
    (hnull : ∀ x ∈ w, B x x = 0) (hreg : ProperOddReg B w)
    (hroot : prop B w = 0) : B (total w) (lvec B w) = 2 * numer B w := by
  rw [cayley_maurer_root_defect B hsymm hw hnull hreg, hroot, zero_mul, zero_add]

end YMEYM.PureYMDR20261018
