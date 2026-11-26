import YMEYM.CayleySoftRegular
import YMEYM.ChiralPionSoft

/-!
# The pion Adler factor of the local scalar-source tree sum on a regular formal path

The hard momenta and the source momentum are arbitrary power series in the soft parameter `X`
(so the hard momenta may recoil), lifted to Laurent series as in `ChiralSoftRegular`. Under the
cyclic channel regularity `CyclicRegularChannels G w` (every odd sublist, including noncontiguous ones, of length
`3 ≤ length ≤ n - 3` in every rotation has a nonzero norm at `X = 0`) the actual source
tree sum specialises to its endpoint value (`treeSum_specializes`). Combining this with the exact
endpoint zero `ChiralPionSoft.treeSum_soft_zero` gives the first-order soft factor
`treeSum = X · A` for a pion whose momentum vanishes at `X = 0` and null hard momenta at `X = 0`
(`treeSum_soft_order_one`).

Not covered: simultaneous collinear endpoints at which a proper odd channel norm vanishes, and the
disk (double-soft / joint soft-collinear) family.
-/

namespace YMEYM.SourceSoftSeries

noncomputable section

open CayleyTrees ChiralAction ChiralSoftRegular CayleySoftRegular ChiralPionSoft

variable {K : Type*} [Field K]

theorem specializes_const (c : K) :
    Specializes (((inclusion (K := K)).comp PowerSeries.C) c) c :=
  ⟨PowerSeries.C c, rfl, by simp⟩

theorem specializes_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries K) (g : ι → K)
    (h : ∀ i ∈ s, Specializes (f i) (g i)) : Specializes (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specializes_zero (K := K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact specializes_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- The vertex `V_{φ,n}` specialises slotwise. -/
theorem specializes_Vphi (n : ℕ) (t : Fin n → LaurentSeries K) (t0 : Fin n → K)
    (h : ∀ i, Specializes (t i) (t0 i)) : Specializes (Vphi n t) (Vphi n t0) := by
  unfold Vphi
  refine specializes_mul ?_ ?_
  · have hc := specializes_const (K := K) ((-1) ^ (n / 2 - 2) / 12)
    simpa only [map_div₀, map_pow, map_neg, map_one, map_ofNat] using hc
  · unfold oddGapSum
    apply specializes_finset_sum
    intro p _
    exact specializes_mul (specializes_mul (specializes_mul (h _) (h _)) (h _)) (h _)

theorem specializes_Vlist_map {α : Type*} (l : List α) (f : α → LaurentSeries K) (g : α → K)
    (h : ∀ a ∈ l, Specializes (f a) (g a)) : Specializes (Vlist (l.map f)) (Vlist (l.map g)) := by
  unfold Vlist
  rw [Vphi_cast (List.length_map f (as := l)).symm, Vphi_cast (List.length_map g (as := l)).symm]
  apply specializes_Vphi
  intro i
  have hi : (i : ℕ) < l.length := i.isLt
  simp only [Fin.val_cast]
  rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
    List.getElem_map, List.getElem_map]
  exact h _ (List.getElem_mem hi)

theorem specializes_inv_nat (r : ℕ) :
    CayleySoftRegular.Specializes (1 / (r : LaurentSeries K)) (1 / (r : K)) := by
  have hc := specializes_const (K := K) (1 / (r : K))
  simpa only [map_div₀, map_natCast, map_one] using hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block variable `t_B = 2 B(P_B, P)` specialises. -/
theorem specializes_tBlock (G : Matrix ι ι K) (P : ι → PowerSeries K)
    (b : List (ι → PowerSeries K)) :
    Specializes (tBlock (metric G) (lift P) (b.map lift))
      (tBlock (Matrix.toBilin' G) (atZero P) (b.map atZero)) := by
  refine ⟨2 * seriesMetric G b.sum P, ?_, ?_⟩
  · simp only [tBlock, total, lift_sum, metric_lift, map_mul, map_ofNat]
  · simp only [tBlock, total, zero_sum, map_mul, map_ofNat, metric_zero]

/-- **The source tree sum specialises to its endpoint value** on a regular formal path (hard
momenta and source momentum arbitrary power series; the older sufficient condition on all odd sublists of
length `3 ≤ length ≤ n - 3` is used; `ChiralSoftApplication` proves the interval-only version). -/
theorem treeSum_specializes (G : Matrix ι ι K) (P : ι → PowerSeries K)
    (w : List (ι → PowerSeries K)) (hr : CyclicRegularChannels G w) :
    Specializes (treeSum (metric G) (lift P) (w.map lift))
      (treeSum (Matrix.toBilin' G) (atZero P) (w.map atZero)) := by
  unfold treeSum
  rw [List.length_map, List.length_map]
  apply specializes_sum
  intro j hj
  rw [← List.map_rotate, ← List.map_rotate, srcSplits_map, srcSplits_map, List.map_map,
    List.map_map]
  apply specializes_sum
  intro p hp
  simp only [Function.comp_def, List.length_map, List.map_map]
  refine specializes_mul (specializes_mul (specializes_inv_nat _) ?_) ?_
  · exact specializes_Vlist_map p _ _ (fun b _ => specializes_tBlock G P b)
  · refine specializes_prod p _ _ (fun b hb => current_specializes G b ?_)
    intro c hcb h3 hcl hodd
    apply hr j (List.mem_range.mp hj) c (hcb.trans (ChiralDegree.source_block_sublist hp hb)) h3
    · have := ChiralDegree.source_block_length hp hb
      simp only [List.length_rotate] at this
      omega
    · exact hodd

/-- Cyclic channel regularity at the endpoint follows from `CyclicRegularChannels`. -/
theorem cycReg_of_cyclicRegularChannels (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hr : CyclicRegularChannels G w) : CycReg (Matrix.toBilin' G) (w.map atZero) := by
  intro j hj u hu ho h3 hl
  rw [List.length_map] at hj hl
  rw [← List.map_rotate] at hu
  obtain ⟨c, hc, rfl⟩ := List.sublist_map_iff.mp hu.sublist
  rw [List.length_map] at ho h3 hl
  have := hr j hj c hc h3 (by omega) (Nat.odd_iff.mpr ho)
  simpa [prop, total] using this

/-- **First-order pion soft factor of the local scalar-source tree sum on a regular formal path
with hard recoil.** If pion `i` has vanishing momentum at `X = 0`, all hard momenta are null at
`X = 0`, and `CyclicRegularChannels G w` holds, then the actual `eq:alln-action` tree sum is
`X` times a power series. -/
theorem treeSum_soft_order_one [CharZero K] (G : Matrix ι ι K) (P : ι → PowerSeries K)
    (w : List (ι → PowerSeries K)) (i : ℕ) (hi : i < w.length) (hsoft : atZero w[i] = 0)
    (hnull : ∀ v ∈ w.map atZero, Matrix.toBilin' G v v = 0)
    (hr : CyclicRegularChannels G w) :
    ∃ A : PowerSeries K, treeSum (metric G) (lift P) (w.map lift) =
      inclusion (PowerSeries.X * A) := by
  obtain ⟨A, hA, h0A⟩ := treeSum_specializes G P w hr
  have hin : i < (w.map atZero).length := by simpa using hi
  have hz : treeSum (Matrix.toBilin' G) (atZero P) (w.map atZero) = 0 := by
    apply treeSum_soft_zero_at (Matrix.toBilin' G) (atZero P) (w.map atZero) i hin
    · simpa using hsoft
    · intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact hnull v (List.take_subset _ _ h)
      · exact hnull v (List.drop_subset _ _ h)
    · exact cycReg_of_cyclicRegularChannels G w hr
  have hdiv : (PowerSeries.X : PowerSeries K) ∣ A := PowerSeries.X_dvd_iff.mpr (h0A.trans hz)
  obtain ⟨Q, hQ⟩ := hdiv
  exact ⟨Q, by rw [← hA, hQ]⟩

end

end YMEYM.SourceSoftSeries
