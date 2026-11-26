import YMEYM.ChiralAction
import YMEYM.CayleyDegree

/-!
# The degree-eight bound for the actual chiral tree sum

This proves the bound for `ChiralAction.treeSum` at every word length.
The metric is constant and all momentum components have degree at most one.
Only proper odd blocks require nonzero quadratic leading propagators.
`ConservedChannel` separately proves existence of conserved separating shifts
with prescribed nonzero channel leading terms. No amplitude degree bound is
included in the hypotheses here.

Paper v1.14: `eq:alln-action` and `eq:soft-degree-count`.
-/

namespace YMEYM.ChiralDegree

noncomputable section

open CayleyTrees ChiralAction CayleyDegree

variable {K : Type*} [Field K]

theorem vertex_degree (n : ℕ) (t : Fin n → RatFunc K)
    (ht : ∀ i, (t i).intDegree ≤ 2) : (Vphi n t).intDegree ≤ 8 := by
  have hs : (oddGapSum n t).intDegree ≤ 8 := by
    unfold oddGapSum
    apply finset_sum_degree_le _ _ (by norm_num)
    intro p _
    have h4 := mul_degree_le (by norm_num : (0:ℤ) ≤ 2+2) (ht p.1) (ht p.2.1)
    have h6 := mul_degree_le (by norm_num : (0:ℤ) ≤ 4+2) h4 (ht p.2.2.1)
    exact mul_degree_le (by norm_num : (0:ℤ) ≤ 6+2) h6 (ht p.2.2.2)
  have hc : (((-1:RatFunc K)^(n/2-2))/12).intDegree ≤ 0 := by
    have he : ((-1:RatFunc K)^(n/2-2))/12 = RatFunc.C ((-1:K)^(n/2-2)/12) := by
      simp [map_ofNat]
    rw [he, RatFunc.intDegree_C]
  exact mul_degree_le (by norm_num : (0:ℤ) ≤ 0+8) hc hs

theorem Vlist_degree (ts : List (RatFunc K))
    (ht : ∀ t ∈ ts, t.intDegree ≤ 2) : (Vlist ts).intDegree ≤ 8 := by
  apply vertex_degree
  intro i
  rw [List.getD_eq_getElem _ _ i.isLt]
  exact ht _ (List.getElem_mem _)

theorem source_block_sublist {α : Type*} {w : List α} {p : List (List α)}
    (hp : p ∈ srcSplits w) {b : List α} (hb : b ∈ p) : b.Sublist w := by
  rw [← (mem_srcSplits_iff.mp hp).1]
  exact (List.infix_of_mem_flatten hb).sublist

/-- At least three nonempty companion blocks remain at the source vertex. -/
theorem source_block_length {α : Type*} {w : List α} {p : List (List α)}
    (hp : p ∈ srcSplits w) {b : List α} (hb : b ∈ p) : b.length+3 ≤ w.length := by
  obtain ⟨hf,hne,h4,-,-⟩ := mem_srcSplits_iff.mp hp
  obtain ⟨l₁,l₂,rfl⟩ := List.append_of_mem hb
  have h1 : l₁.length ≤ (l₁.map List.length).sum := by
    have := List.length_le_sum_of_one_le (l₁.map List.length) (by
      intro n hn
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
      exact List.length_pos_of_ne_nil (hne c (by simp [hc])))
    simpa using this
  have h2 : l₂.length ≤ (l₂.map List.length).sum := by
    have := List.length_le_sum_of_one_le (l₂.map List.length) (by
      intro n hn
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
      exact List.length_pos_of_ne_nil (hne c (by simp [hc])))
    simpa using this
  have hw : w.length = (l₁.map List.length).sum + (b.length+(l₂.map List.length).sum) := by
    rw [← hf, List.length_flatten, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  simp only [List.length_append, List.length_cons] at h4
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem charge_degree (G : Matrix ι ι K) (P : ι → RatFunc K) (b : List (ι → RatFunc K))
    (hP : LinearMomentum P) (hb : ∀ v ∈ b, LinearMomentum v) :
    (tBlock (metric G) P b).intDegree ≤ 2 := by
  have hc : (2:RatFunc K).intDegree ≤ 0 := by
    have he : (2:RatFunc K) = RatFunc.C (2:K) := by simp [map_ofNat]
    rw [he, RatFunc.intDegree_C]
  exact mul_degree_le (by norm_num : (0:ℤ) ≤ 0+2) hc
    (metric_degree G _ _ (linear_sum b hb) hP)

/-- Only channels shorter than the full hard word occur in this condition. -/
def CyclicLeadingRegular (G : Matrix ι ι K) (w : List (ι → RatFunc K)) : Prop :=
  ∀ j < w.length, LeadingRegular G (w.rotate j) (w.length-3)

theorem treeSum_degree (G : Matrix ι ι K) (P : ι → RatFunc K)
    (w : List (ι → RatFunc K)) (hP : LinearMomentum P)
    (hw : ∀ v ∈ w, LinearMomentum v) (hr : CyclicLeadingRegular G w) :
    (treeSum (metric G) P w).intDegree ≤ 8 := by
  unfold treeSum
  apply sum_degree_le _ (by norm_num)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have hjlt := List.mem_range.mp hj
  apply sum_degree_le _ (by norm_num)
  intro y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
  have hrot : ∀ v ∈ w.rotate j, LinearMomentum v := by
    intro v hv
    exact hw v ((List.mem_rotate).mp hv)
  have hv : (Vlist (p.map (tBlock (metric G) P))).intDegree ≤ 8 := by
    apply Vlist_degree
    intro t ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    exact charge_degree G P b hP (fun v hv => hrot v ((source_block_sublist hp hb).subset hv))
  have hc : ((p.map (curr (metric G))).prod).intDegree ≤ 0 := by
    apply prod_degree_le_zero
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    apply current_degree G b
    · intro v hv
      exact hrot v ((source_block_sublist hp hb).subset hv)
    · intro c hcb h3 hcl hodd
      apply hr j hjlt c (hcb.trans (source_block_sublist hp hb)) h3
      · have hlen := source_block_length hp hb
        simp only [List.length_rotate] at hlen
        omega
      · exact hodd
  have hweight : ((1:RatFunc K)/(p.length:RatFunc K)).intDegree ≤ 0 := by
    have he : (1:RatFunc K)/(p.length:RatFunc K) = RatFunc.C (1/(p.length:K)) := by simp
    rw [he, RatFunc.intDegree_C]
  exact mul_degree_le (by norm_num : (0:ℤ) ≤ 8+0)
    (mul_degree_le (by norm_num : (0:ℤ) ≤ 0+8) hweight hv) hc

end

end YMEYM.ChiralDegree
