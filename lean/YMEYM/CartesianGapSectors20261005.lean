import Mathlib.Data.List.Nodup
import Mathlib.Data.List.MinMax
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Actual positive gap lists admit finitely many Cartesian maximum-gap
ratio charts.  No disk integral, Jacobian, residue, or factorization is an
input to this file.  Pairwise distinct gaps exclude explicit tie seams.
-/

namespace YMEYM.CartesianGapSectors20261005

set_option autoImplicit false
noncomputable section

inductive GapShape where
  | leaf : GapShape
  | node : GapShape → GapShape → GapShape
deriving DecidableEq

def GapShape.size : GapShape → ℕ
  | .leaf => 0
  | .node l r => l.size + r.size + 1

/-- Ratios are attached to actual gap positions, in inorder. -/
inductive GapChart where
  | leaf : GapChart
  | node : ℝ → GapChart → GapChart → GapChart

def GapChart.shape : GapChart → GapShape
  | .leaf => .leaf
  | .node _ l r => .node l.shape r.shape

/-- Unnormalized gaps are products of the ratios along root-to-node paths. -/
def GapChart.rawGaps : GapChart → List ℝ
  | .leaf => []
  | .node a l r =>
      (l.rawGaps.map (a * ·)) ++ a :: (r.rawGaps.map (a * ·))

def GapChart.strictChild : GapChart → Prop
  | .leaf => True
  | .node a l r => 0 < a ∧ a < 1 ∧ l.strictChild ∧ r.strictChild

def GapChart.rootAdmissible : GapChart → Prop
  | .leaf => False
  | .node a l r => a = 1 ∧ l.strictChild ∧ r.strictChild

def GapChart.normalizedGaps (T : GapChart) : List ℝ :=
  T.rawGaps.map (· / T.rawGaps.sum)

theorem rawGaps_length (T : GapChart) : T.rawGaps.length = T.shape.size := by
  induction T with
  | leaf => rfl
  | node a l r ihl ihr =>
    simp only [GapChart.rawGaps, GapChart.shape, GapShape.size,
      List.length_append, List.length_map, List.length_cons, ihl, ihr]
    omega

theorem normalizedGaps_length (T : GapChart) :
    T.normalizedGaps.length = T.shape.size := by
  simp only [GapChart.normalizedGaps, List.length_map, rawGaps_length]

theorem positive_finite_maximum (g : List ℝ) (hne : g ≠ []) :
    ∃ m, m ∈ g ∧ ∀ x ∈ g, x ≤ m := by
  induction g with
  | nil => exact (hne rfl).elim
  | cons a bs ih =>
    cases bs with
    | nil => exact ⟨a, by simp, by simp⟩
    | cons b bs =>
      obtain ⟨m, hm, hmax⟩ := ih (by simp)
      by_cases ham : a ≤ m
      · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ham
        · exact hmax x hx
      · refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact (hmax x hx).trans (le_of_lt (lt_of_not_ge ham))

/-- Strict maxima on each proper subarray follow from the actual Nodup list. -/
theorem maximum_split (g : List ℝ) (hne : g ≠ []) (hnd : g.Nodup) :
    ∃ l m r, g = l ++ m :: r ∧
      l.Nodup ∧ r.Nodup ∧
      (∀ x ∈ l, x < m) ∧ (∀ x ∈ r, x < m) := by
  obtain ⟨m, hm, hmax⟩ := positive_finite_maximum g hne
  obtain ⟨l, r, hg⟩ := List.mem_iff_append.mp hm
  have hsplit : g = l ++ m :: r := hg
  have hn : (l ++ m :: r).Nodup := by simpa only [← hsplit] using hnd
  have ha := List.nodup_append.mp hn
  have hr := List.nodup_cons.mp ha.2.1
  refine ⟨l, m, r, hsplit, ha.1, hr.2, ?_, ?_⟩
  · intro x hx
    have hxm : x ≠ m := ha.2.2 x hx m (by simp)
    exact lt_of_le_of_ne (hmax x (by simp [hsplit, hx])) hxm
  · intro x hx
    have hxm : x ≠ m := by
      intro h
      exact hr.1 (by simpa only [h] using hx)
    exact lt_of_le_of_ne (hmax x (by simp [hsplit, hx])) hxm

theorem sum_map_div (g : List ℝ) (p : ℝ) :
    (g.map (· / p)).sum = g.sum / p := by
  induction g with
  | nil => simp
  | cons a bs ih => simp only [List.map_cons, List.sum_cons, ih]; exact (add_div _ _ _).symm

theorem strictChild_rawGaps_bounds (T : GapChart) (hT : T.strictChild) :
    ∀ x ∈ T.rawGaps, 0 < x ∧ x < 1 := by
  induction T with
  | leaf => simp [GapChart.rawGaps]
  | node a l r ihl ihr =>
    obtain ⟨ha, ha1, hl, hr⟩ := hT
    intro x hx
    simp only [GapChart.rawGaps, List.mem_append, List.mem_cons, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl | ⟨y, hy, rfl⟩
    · obtain ⟨hy0, hy1⟩ := ihl hl y hy
      exact ⟨mul_pos ha hy0, (by nlinarith)⟩
    · exact ⟨ha, ha1⟩
    · obtain ⟨hy0, hy1⟩ := ihr hr y hy
      exact ⟨mul_pos ha hy0, (by nlinarith)⟩

theorem rootAdmissible_rawGaps_bounds (T : GapChart) (hT : T.rootAdmissible) :
    1 ∈ T.rawGaps ∧ ∀ x ∈ T.rawGaps, 0 < x ∧ x ≤ 1 := by
  cases T with
  | leaf => exact hT.elim
  | node a l r =>
    obtain ⟨rfl, hl, hr⟩ := hT
    simp only [GapChart.rawGaps, one_mul, List.map_id']
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · have h := strictChild_rawGaps_bounds l hl x hx
      exact ⟨h.1, h.2.le⟩
    · exact ⟨by norm_num, le_rfl⟩
    · have h := strictChild_rawGaps_bounds r hr x hx
      exact ⟨h.1, h.2.le⟩

theorem rootAdmissible_normalizedGaps_unit (T : GapChart) (hT : T.rootAdmissible) :
    (∀ x ∈ T.normalizedGaps, 0 < x) ∧ T.normalizedGaps.sum = 1 := by
  obtain ⟨hmem, hpos⟩ := rootAdmissible_rawGaps_bounds T hT
  have hne : T.rawGaps ≠ [] := by intro h; simp only [h, List.not_mem_nil] at hmem
  have hsum : 0 < T.rawGaps.sum := List.sum_pos T.rawGaps (fun x hx => (hpos x hx).1) hne
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact div_pos (hpos y hy).1 hsum
  · simp only [GapChart.normalizedGaps, sum_map_div, div_self hsum.ne']

theorem scale_child_gaps (g : List ℝ) (m p : ℝ) (hm : m ≠ 0) (hp : p ≠ 0) :
    (g.map (· / m)).map ((m / p) * ·) = g.map (· / p) := by
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x _
  field_simp

/-- Recursive largest-gap construction, with the parent scale supplied by
the actual coordinates.  No prescribed denominator decomposition occurs. -/
theorem exists_strictChild_of_gaps (g : List ℝ) (p : ℝ) (hp : 0 < p)
    (hpos : ∀ x ∈ g, 0 < x) (hbound : ∀ x ∈ g, x < p) (hnd : g.Nodup) :
    ∃ T : GapChart, T.strictChild ∧ T.rawGaps = g.map (· / p) := by
  have hs : ∀ n : ℕ, ∀ g : List ℝ, g.length = n → ∀ p : ℝ, 0 < p →
      (∀ x ∈ g, 0 < x) → (∀ x ∈ g, x < p) → g.Nodup →
      ∃ T : GapChart, T.strictChild ∧ T.rawGaps = g.map (· / p) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hlen p hp hpos hbound hnd
      by_cases hn : g = []
      · subst g
        exact ⟨.leaf, trivial, rfl⟩
      · obtain ⟨l, m, r, hsplit, hnl, hnr, hml, hmr⟩ := maximum_split g hn hnd
        have hmm : m ∈ g := by simp [hsplit]
        have hm : 0 < m := hpos m hmm
        have hmp : m < p := hbound m hmm
        have hl : l.length < n := by simp only [hsplit, List.length_append, List.length_cons] at hlen; omega
        have hr : r.length < n := by simp only [hsplit, List.length_append, List.length_cons] at hlen; omega
        obtain ⟨L, hL, hLg⟩ := ih l.length hl l rfl m hm
          (fun x hx => hpos x (by simp [hsplit, hx])) hml hnl
        obtain ⟨R, hR, hRg⟩ := ih r.length hr r rfl m hm
          (fun x hx => hpos x (by simp [hsplit, hx])) hmr hnr
        refine ⟨.node (m / p) L R,
          ⟨div_pos hm hp, (div_lt_one hp).mpr hmp, hL, hR⟩, ?_⟩
        simp only [GapChart.rawGaps, hLg, hRg,
          scale_child_gaps _ m p hm.ne' hp.ne', hsplit, List.map_append, List.map_cons]
  exact hs g.length g rfl p hp hpos hbound hnd

/-- Every actual point of the positive unit-gap simplex outside tie seams
has a Cartesian ratio chart with root 1 and all remaining ratios in (0,1). -/
theorem exists_rootChart_of_unit_gaps (g : List ℝ)
    (hpos : ∀ x ∈ g, 0 < x) (hsum : g.sum = 1) (hnd : g.Nodup) :
    ∃ T : GapChart, T.rootAdmissible ∧ T.normalizedGaps = g := by
  have hne : g ≠ [] := by intro h; simp only [h, List.sum_nil] at hsum; norm_num at hsum
  obtain ⟨l, m, r, hsplit, hnl, hnr, hml, hmr⟩ := maximum_split g hne hnd
  have hm : 0 < m := hpos m (by simp [hsplit])
  obtain ⟨L, hL, hLg⟩ := exists_strictChild_of_gaps l m hm
    (fun x hx => hpos x (by simp [hsplit, hx])) hml hnl
  obtain ⟨R, hR, hRg⟩ := exists_strictChild_of_gaps r m hm
    (fun x hx => hpos x (by simp [hsplit, hx])) hmr hnr
  have hraw : (GapChart.node 1 L R).rawGaps = g.map (· / m) := by
    simp only [GapChart.rawGaps, hLg, hRg, hsplit, List.map_append,
      List.map_cons, one_mul, div_self hm.ne']
    congr 1 <;> simp
  refine ⟨.node 1 L R, ⟨rfl, hL, hR⟩, ?_⟩
  simp only [GapChart.normalizedGaps, hraw, sum_map_div, hsum,
    List.map_map, Function.comp_def]
  calc
    g.map (fun x => x / m / (1 / m)) = g.map (fun x => x) := by
      apply List.map_congr_left
      intro x _
      field_simp
    _ = g := List.map_id' g

/-- Explicit finite list of shapes of bounded height; its size filter
provides a finite chart index family for each multiplicity. -/
def candidateShapes : ℕ → List GapShape
  | 0 => [.leaf]
  | n + 1 => .leaf :: (candidateShapes n).flatMap
      (fun l => (candidateShapes n).map (GapShape.node l))

theorem shape_mem_candidateShapes (n : ℕ) (T : GapShape) (h : T.size ≤ n) :
    T ∈ candidateShapes n := by
  induction n generalizing T with
  | zero =>
    cases T with
    | leaf => simp [candidateShapes]
    | node l r => simp only [GapShape.size] at h; omega
  | succ n ih =>
    cases T with
    | leaf => simp [candidateShapes]
    | node l r =>
      have hl : l.size ≤ n := by simp only [GapShape.size] at h; omega
      have hr : r.size ≤ n := by simp only [GapShape.size] at h; omega
      simp only [candidateShapes, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      exact ⟨l, ih l hl, r, ih r hr, rfl⟩

def shapesOfGapCount (n : ℕ) : List GapShape :=
  (candidateShapes n).filter (fun T => T.size = n)

theorem shape_mem_shapesOfGapCount (T : GapShape) : T ∈ shapesOfGapCount T.size := by
  simp only [shapesOfGapCount, List.mem_filter, decide_eq_true_eq]
  exact ⟨shape_mem_candidateShapes _ _ le_rfl, trivial⟩

/-- A finite chart cover derived from the actual gap list, at arbitrary
length.  The codomain equality is literal equality of normalized gaps. -/
theorem finite_cartesian_cover (g : List ℝ)
    (hpos : ∀ x ∈ g, 0 < x) (hsum : g.sum = 1) (hnd : g.Nodup) :
    ∃ S ∈ shapesOfGapCount g.length, ∃ T : GapChart,
      T.shape = S ∧ T.rootAdmissible ∧ T.normalizedGaps = g := by
  obtain ⟨T, hT, hg⟩ := exists_rootChart_of_unit_gaps g hpos hsum hnd
  refine ⟨T.shape, ?_, T, rfl, hT, hg⟩
  have hlen : T.shape.size = g.length := by
    rw [← normalizedGaps_length, hg]
  simpa only [hlen] using shape_mem_shapesOfGapCount T.shape

/-- The input is also available directly from the ordered real chart,
without assuming that a given positive list already came from positions. -/
def consecutiveGaps {m : ℕ} (z : Fin (m + 1) → ℝ) : List ℝ :=
  List.ofFn (fun i : Fin m => z i.succ - z i.castSucc)

theorem consecutiveGaps_length {m : ℕ} (z : Fin (m + 1) → ℝ) :
    (consecutiveGaps z).length = m := by
  simp [consecutiveGaps]

theorem consecutiveGaps_positive {m : ℕ} (z : Fin (m + 1) → ℝ)
    (hz : StrictMono z) : ∀ x ∈ consecutiveGaps z, 0 < x := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact sub_pos.mpr (hz (by simp))

theorem consecutiveGaps_sum {m : ℕ} (z : Fin (m + 1) → ℝ) :
    (consecutiveGaps z).sum = z (Fin.last m) - z 0 := by
  simp only [consecutiveGaps, List.sum_ofFn]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hh := ih (fun i => z i.castSucc)
    simp only [Fin.castSucc_succ] at hh
    rw [hh]
    change z ((Fin.last m).castSucc) - z 0 +
      (z (Fin.last (m + 1)) - z ((Fin.last m).castSucc)) =
      z (Fin.last (m + 1)) - z 0
    ring

/-- Actual ordered points in the 0,1,infinity gauge, with precisely the
gap-tie exclusion stated separately from strict ordering. -/
theorem finite_cartesian_cover_of_ordered_points {m : ℕ} (z : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (hzero : z 0 = 0) (hone : z (Fin.last m) = 1)
    (hseam : (consecutiveGaps z).Nodup) :
    ∃ S ∈ shapesOfGapCount m, ∃ T : GapChart,
      T.shape = S ∧ T.rootAdmissible ∧ T.normalizedGaps = consecutiveGaps z := by
  simpa only [consecutiveGaps_length] using finite_cartesian_cover
    (consecutiveGaps z) (consecutiveGaps_positive z hz)
    (by rw [consecutiveGaps_sum, hone, hzero, sub_zero]) hseam

end
end YMEYM.CartesianGapSectors20261005
