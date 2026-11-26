import YMEYM.DoubleSoftContract

/-! The complete cyclic endpoint domain and the existing positional domain. -/

set_option autoImplicit false
universe u v

namespace PionProjection.DoubleSoft

open YMEYM
open CayleyCollinearInterpolation ChiralSoftRegular

private theorem endpoint_prefix {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) :
    (word l M r).map endpoint ++ [0] = endpointWord l M r := by
  simp [word, endpointWord, endpoint, List.append_assoc, Function.comp_def]

private theorem endpoint_interval {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    {s d : ℕ} (h : s + d ≤ (word l M r).length) :
    (((word l M r).drop s).take d).map endpoint = ((endpointWord l M r).drop s).take d := by
  have hs : s ≤ ((word l M r).map endpoint).length := by simpa using (show s ≤ (word l M r).length by omega)
  have hd : d ≤ (((word l M r).map endpoint).drop s).length := by
    simp only [List.length_drop, List.length_map]
    omega
  rw [List.map_take, List.map_drop, ← endpoint_prefix, List.drop_append_of_le_length hs,
    List.take_append_of_le_length hd]

private theorem cyclic_take_of_le {α : Type*} (w : List α) {s d : ℕ}
    (h : s + d ≤ w.length) :
    (w.rotate s).take d = (w.drop s).take d := by
  rw [List.rotate_eq_drop_append_take (show s ≤ w.length by omega),
    List.take_append_of_le_length]
  simp only [List.length_drop]
  omega

private theorem cyclic_complement {α : Type*} (w : List α) {s d : ℕ}
    (hs : s ≤ w.length) (hd : d ≤ w.length) (h : w.length ≤ s + d) :
    (w.rotate s).drop d = (w.drop (s + d - w.length)).take (w.length - d) := by
  rw [List.rotate_eq_drop_append_take hs, List.drop_append]
  have hnil : (w.drop s).drop d = [] := by
    apply List.drop_eq_nil_of_le
    simp only [List.length_drop]
    omega
  rw [hnil, List.nil_append, List.length_drop, List.drop_take]
  have hRemaining : w.length - s + s = w.length := Nat.sub_add_cancel hs
  have hUsed : d - (w.length - s) + (w.length - s) = d :=
    Nat.sub_add_cancel (by omega)
  have hStart : d - (w.length - s) = s + d - w.length := by omega
  have hSize : s - (s + d - w.length) = w.length - d := by omega
  rw [hStart, hSize]

private theorem prop_cyclic_complement {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (w : List V) (h : w.sum = 0) (s d : ℕ) :
    CayleyTrees.prop B ((w.rotate s).take d) = CayleyTrees.prop B ((w.rotate s).drop d) := by
  have htotal : ((w.rotate s).take d).sum + ((w.rotate s).drop d).sum = 0 := by
    rw [← List.sum_append, List.take_append_drop, (List.rotate_perm w s).sum_eq, h]
  have hneg : ((w.rotate s).take d).sum = -((w.rotate s).drop d).sum :=
    eq_neg_of_add_eq_zero_left htotal
  simp [CayleyTrees.prop, CayleyTrees.total, hneg]

theorem a3 : A3Contract.{u, v} := by
  intro K _ ι _ _ G Q l M r hEven hHardSum
  let w := endpointWord l M r
  have hn : w.length = M.length + 4 := by
    simp [w, endpointWord, hardWord]
  have hpos : (word l M r).length + 1 = w.length := by
    rw [CayleyCollinearDomain.word_length, hn]
  have hh : (hardWord l M r).length + 2 = w.length := by
    rw [CayleyCollinearDomain.hardWord_length, hn]
  have hEvenWord : w.length % 2 = 0 := by omega
  have hSum : w.sum = 0 := by simp [w, endpointWord, hHardSum]
  constructor
  · rintro ⟨hGeneric, hL, hR⟩
    refine ⟨?_, hL, hR⟩
    intro s d hOdd hMin hMax hEnd hExc0 hExc1
    have hs : s < w.length := by omega
    have hb : ¬ (d = 3 ∧ (s + 3 = w.length ∨ s + 2 = w.length)) := by omega
    have hc : ¬ (d + 3 = w.length ∧ (s = 0 ∨ s = 1)) := by omega
    have h := hGeneric s d hOdd hMin (show d + 3 ≤ w.length by omega) hs hb hc
    have hEnd' : s + d ≤ (word l M r).length := by omega
    rw [endpoint_interval l M r hEnd']
    change CayleyTrees.prop (Matrix.toBilin' G) ((w.drop s).take d) ≠ 0
    rwa [cyclic_take_of_le w (show s + d ≤ w.length by omega)] at h
  · intro hDomain
    refine ⟨?_, hDomain.left, hDomain.right⟩
    intro s d hOdd hMin hMax hs hb hc
    change d + 3 ≤ w.length at hMax
    change s < w.length at hs
    change ¬ (d = 3 ∧ (s + 3 = w.length ∨ s + 2 = w.length)) at hb
    change ¬ (d + 3 = w.length ∧ (s = 0 ∨ s = 1)) at hc
    change CayleyTrees.prop (Matrix.toBilin' G) ((w.rotate s).take d) ≠ 0
    have hInterval : ∀ start len : ℕ, len % 2 = 1 → 3 ≤ len → len + 3 ≤ w.length →
        start + len < w.length →
        ¬ (start = 0 ∧ len + 3 = w.length) →
        ¬ (start = 1 ∧ len + 3 = w.length) →
        CayleyTrees.prop (Matrix.toBilin' G) ((w.drop start).take len) ≠ 0 := by
      intro start len ho hl hu hEnd hEx0 hEx1
      have h := hDomain.interval start len ho hl (by omega) (by omega) (by omega) (by omega)
      rw [endpoint_interval l M r (show start + len ≤ (word l M r).length by omega)] at h
      exact h
    by_cases hCut : s + d < w.length
    · rw [cyclic_take_of_le w (show s + d ≤ w.length by omega)]
      apply hInterval s d hOdd hMin hMax hCut <;> omega
    · rw [prop_cyclic_complement (Matrix.toBilin' G) w hSum s d,
        cyclic_complement w (show s ≤ w.length by omega) (show d ≤ w.length by omega)
          (show w.length ≤ s + d by omega)]
      apply hInterval (s + d - w.length) (w.length - d) <;> omega

end PionProjection.DoubleSoft
