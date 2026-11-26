import YMEYM.CayleyShuffleReverse

/-! Boundary Adler identities under one-sided recursive domains.
The absent final-letter channels never enter the EOM cancellation; currents
containing the appended zero vanish before any division. After reversal this
permits precisely the hard-prefix zero channel in component 047.
-/
set_option autoImplicit false
namespace YMEYM.CayleyBoundarySoft
open CayleyTrees CayleyRowIdentity CayleyShuffleSplits CayleyShuffleReverse
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V)

/-- Only the odd prefixes are inverted in the even-word EOM. -/
theorem E_oddSum_prefix (w : List V) (hw : w.length % 2 = 0) (hne : w ≠ [])
    (hnull : ∀ x ∈ w, B x x = 0)
    (hr : ∀ c, c <+: w → c.length % 2 = 1 → 3 ≤ c.length → prop B c ≠ 0) :
    ((cOS w).map fun p => wt B p * B (oddSum p) (oddSum p)).sum = 0 := by
  rw [sum_cOS_lastBlock hne]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hz
  have hab' : ab.1 ++ ab.2 = w := mem_cuts.mp hab
  by_cases hv : ab.2.length % 2 = 1
  · rw [if_pos hv]
    have hc : ab.1.length % 2 = 1 := by
      have := congrArg List.length hab'
      rw [List.length_append] at this
      omega
    have key : ∀ q ∈ cOS ab.1,
        wt B (q ++ [ab.2]) * B (oddSum (q ++ [ab.2])) (oddSum (q ++ [ab.2]))
          = (-(curr B ab.2)) * (wt B q * B (oddSum q) (oddSum q)) := by
      intro q hq
      have hq' := (length_mod_two_of_mem_cOS hq).trans hc
      rw [oddSum_concat_odd hq', wt_concat, wt,
        show (q.length + 1) / 2 = q.length / 2 + 1 by omega, pow_succ]
      ring
    rw [List.map_congr_left key, List.sum_map_mul_left,
      E_oddSum_of_odd B hc (fun x hx => hnull x (hab' ▸ List.mem_append_left _ hx))
        (fun h3 => hr ab.1 ⟨ab.2, hab'⟩ hc h3), mul_zero]
  · rw [if_neg hv]

theorem E0_dropLast (w : List V) (hnull : ∀ x ∈ w, B x x = 0)
    (hr : OddReg B w.dropLast) (hw : w.length % 2 = 0) :
    blockFactor B w 0 = 0 := by
  by_cases he : w = []
  · subst w; exact blockFactor_nil B 0
  have h := E_oddSum_prefix B w hw he hnull (by
    intro c hc ho h3
    obtain ⟨d, hd⟩ := hc
    have hdn : d ≠ [] := by
      intro hz; subst d; simp only [List.append_nil] at hd; rw [hd, hw] at ho; omega
    have hsub : c <:+: w.dropLast := by
      rw [← hd, List.dropLast_append_of_ne_nil hdn]
      exact ⟨[], d.dropLast, by simp⟩
    exact hr c hsub ho h3)
  rw [cOS_eq_evenSplits hw he] at h
  simpa [blockFactor, wt, mul_comm, mul_left_comm, mul_assoc] using h

/-- Root-adjacent soft zero with no condition on channels containing the last
hard letter. This is an identity of the actual totalized recursion at zero. -/
theorem numer_append_zero (w : List V) (hnull : ∀ v ∈ w, B v v = 0)
    (hr : OddReg B w.dropLast) (heven : w.length % 2 = 0) :
    numer B (w ++ [0]) = 0 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rw [numer_append_split, E0_dropLast B w hnull hr heven, add_zero]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨cv, hc, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hcv, hne⟩ := mem_cutsNE.mp hc
    by_cases he : cv.1 = []
    · rw [he, blockFactor_nil, zero_mul]
    have hlen := congrArg List.length hcv
    simp only [List.length_append] at hlen
    have hpos := List.length_pos_of_ne_nil he
    have hlt : cv.2.length < n := by omega
    have hc0 : curr B (cv.2 ++ [(0 : V)]) = 0 := by
      by_cases hp : cv.2.length % 2 = 0
      · have hs : cv.2 <:+: w := ⟨cv.1, [], by simpa using hcv⟩
        have hd : cv.2.dropLast <:+: w.dropLast := by
          rw [← hcv, List.dropLast_append_of_ne_nil hne]
          exact ⟨cv.1, [], by simp⟩
        have hnum := ih cv.2.length hlt cv.2
          (fun v hv => hnull v (hs.subset hv)) (hr.mono B hd) hp rfl
        rw [curr_of_length_ne_one B (by
          simp only [List.length_append, List.length_singleton]
          have := List.length_pos_of_ne_nil hne
          omega), hnum, neg_zero, zero_div]
      · exact curr_of_even B (by simp only [List.length_append, List.length_singleton]; omega)
    rw [hc0, mul_zero]

/-- The excluded hard prefix can be null, including the forced r channel of
the collinear soft endpoint. This does not evaluate a punctured rational
current at its pole: that separate graph is removed before specialization. -/
theorem numer_zero_cons (w : List V) (hnull : ∀ v ∈ w, B v v = 0)
    (hr : OddReg B w.tail) (heven : w.length % 2 = 0) :
    numer B (0 :: w) = 0 := by
  have h := numer_append_zero B w.reverse (fun v hv => hnull v (List.mem_reverse.mp hv))
    (by simpa using hr.reverse B) (by simpa using heven)
  rw [← numer_reverse B (0 :: w)]
  simpa using h

end YMEYM.CayleyBoundarySoft
