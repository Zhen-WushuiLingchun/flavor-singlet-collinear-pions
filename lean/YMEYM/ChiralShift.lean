import YMEYM.ChiralDegree
import YMEYM.AffineChannel
import YMEYM.ConservedChannel

/-!
# A conserved shift for the degree-eight chiral tree bound

The channel list is constructed explicitly from all proper odd sublists of
cyclic rotations of the hard word. Requiring their original norms to be nonzero
selects a sufficient open chart; it can exclude more channels than the actual
planar diagrams require. Repeated labels are allowed and counted with their
multiplicity. No regularity of a subsequently chosen shift is assumed.

Paper v1.14: `eq:alln-action`, `eq:soft-shift`, `eq:soft-degree-count`.
-/

namespace YMEYM.ChiralShift

noncomputable section

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def channels (w : List I) : Finset (List I) :=
  (((List.range w.length).map fun j =>
    ((w.rotate j).sublists.filter fun b =>
      3 ≤ b.length && b.length ≤ w.length-3 && b.length % 2 = 1)).flatten).toFinset

omit [Fintype I] in
theorem mem_channels {w b : List I} {j : ℕ} (hj : j < w.length)
    (hb : b.Sublist (w.rotate j)) (h3 : 3 ≤ b.length)
    (hlen : b.length ≤ w.length-3) (hodd : Odd b.length) : b ∈ channels w := by
  simp only [channels, List.mem_toFinset, List.mem_flatten, List.mem_map]
  refine ⟨_, ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
  simp only [List.mem_filter, List.mem_sublists, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hb, ⟨⟨h3,hlen⟩,Nat.odd_iff.mp hodd⟩⟩

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Counted weights recover the original ordered sum, including repeated labels. -/
theorem sum_counts (p : I → V) (b : List I) :
    (∑ i, (b.count i : K) • p i) = (b.map p).sum := by
  induction b with
  | nil => simp
  | cons j b ih =>
    have hc : ∀ i, ((j::b).count i:K) = (b.count i:K)+(if i=j then 1 else 0) := by
      intro i
      by_cases h : i=j
      · subst i; simp
      · simp [h, Ne.symm h]
    have hs : (∑ i, (if i=j then (1:K) else 0) • p i) = p j := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hc, add_smul, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih, hs, add_comm]

theorem weighted_sum_counts (p : I → V) (a : I → K) (b : List I) :
    (∑ i, ((b.count i:K)*a i) • p i) = (b.map fun i => a i • p i).sum := by
  simpa only [mul_smul] using sum_counts (fun i => a i • p i) b

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shifted (p : I → ι → K) (a : I → K) (i : I) : ι → RatFunc K :=
  AffineChannel.momentum (p i) (-(a i • p i))

omit [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] in
theorem sum_shifted (p : I → ι → K) (a : I → K) (b : List I) :
    (b.map (shifted p a)).sum =
      AffineChannel.momentum (b.map p).sum (b.map fun i => -(a i • p i)).sum := by
  change (b.map fun i => AffineChannel.momentum (p i) (-(a i • p i))).sum = _
  have h := AffineChannel.sum_word (b.map fun i => (p i, -(a i • p i)))
  simpa only [AffineChannel.word, List.map_map, Function.comp_def, shifted] using h

omit [Fintype I] in
theorem cyclic_regular_of_channel_norms (G : Matrix ι ι K) (p : I → ι → K)
    (a : I → K) (w : List I)
    (hr : ∀ b ∈ channels w,
      Matrix.toBilin' G (b.map fun i => a i • p i).sum (b.map fun i => a i • p i).sum ≠ 0) :
    ChiralDegree.CyclicLeadingRegular G (w.map (shifted p a)) := by
  intro j hj b hb h3 hlen hodd
  simp only [List.length_map] at hj hlen
  rw [← List.map_rotate] at hb
  obtain ⟨c,hc,rfl⟩ := List.sublist_map_iff.mp hb
  have hcm : c ∈ channels w := mem_channels hj hc
    (by simpa using h3) (by simpa using hlen) (by simpa using hodd)
  have hn : Matrix.toBilin' G (c.map fun i => -(a i • p i)).sum
      (c.map fun i => -(a i • p i)).sum ≠ 0 := by
    have hneg : ∀ d : List I, (d.map fun i => -(a i • p i)).sum = -(d.map fun i => a i • p i).sum := by
      intro d
      induction d with
      | nil => simp
      | cons i d ih => simp [ih, add_comm]
    simpa only [hneg c, map_neg, LinearMap.neg_apply, neg_neg] using hr c hcm
  change (CayleyDegree.metric G (c.map (shifted p a)).sum (c.map (shifted p a)).sum).intDegree = 2
  rw [sum_shifted]
  exact AffineChannel.channel_degree G _ _ hn

/-- The all-length tree bound on an explicitly constructed conserved shift.
The hypotheses concern only the original momenta and the stated finite chart. -/
theorem exists_conserved_shift_with_source_bound [Infinite K]
    (G : Matrix ι ι K) (p : I → ι → K) (w : List I) (singlet : I)
    (hsum : ∑ i, p i = 0) (hspan : ConservedShift.ComplementsSpan K p)
    (hreg : ∀ b ∈ channels w, Matrix.toBilin' G (b.map p).sum (b.map p).sum ≠ 0) :
    ∃ a : I → K, (∑ i, a i • p i = 0) ∧ (∀ i, a i ≠ 0) ∧
      Function.Injective a ∧ (∀ z : K, ∑ i, (1-z*a i) • p i = 0) ∧
      (ChiralAction.treeSum (CayleyDegree.metric G) (shifted p a singlet)
        (w.map (shifted p a))).intDegree ≤ 8 := by
  classical
  let μ : {b // b ∈ channels w} → I → K := fun b i => (b.val.count i : K)
  have hμ : ∀ b, Matrix.toBilin' G (∑ i, μ b i • p i) (∑ i, μ b i • p i) ≠ 0 := by
    intro b
    simpa only [μ, sum_counts] using hreg b.val b.property
  obtain ⟨a,ha,ha0,hai,har,has⟩ := ConservedChannel.exists_shift_regular_at_infinity
    (Matrix.toBilin' G) p hsum hspan μ hμ
  refine ⟨a,ha,ha0,hai,has,?_⟩
  apply ChiralDegree.treeSum_degree
  · exact AffineChannel.linear_momentum _ _
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact AffineChannel.linear_momentum _ _
  · apply cyclic_regular_of_channel_norms
    intro b hb
    have hn := har ⟨b,hb⟩
    simpa only [μ, weighted_sum_counts] using hn

end

end YMEYM.ChiralShift
