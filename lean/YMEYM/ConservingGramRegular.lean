import YMEYM.ConservingGramMetric
import YMEYM.CayleyRootSoftExtension

namespace YMEYM.ConservingGramRegular
noncomputable section
open YMEYM.CayleyTrees YMEYM.CayleyShuffleReverse YMEYM.CayleyPairingSpecialization
open YMEYM.ConservingGramMetric

variable {K α V : Type*} [Field K] [CharZero K] [Fintype α] [DecidableEq α]
variable [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (p : α → V) (u v : α)

theorem word_sum (w : List α) (hw : w.Nodup) :
    (w.map (letter (K := K))).sum = ∑ i ∈ w.toFinset, letter i :=
  (List.sum_toFinset _ hw).symm

theorem prop_ne_zero (w : List α) (hw : w.Nodup) (h2 : 2 ≤ w.length)
    (hp : w.length < Fintype.card α) :
    prop (metric B p u v) (w.map letter) ≠ 0 := by
  unfold prop total
  rw [word_sum w hw]
  apply sum_norm_ne_zero B p u v w.toFinset
  · simpa [List.toFinset_card_of_nodup hw] using h2
  · simpa [List.toFinset_card_of_nodup hw] using hp

theorem hard_oddSubwords (w : List α) (hw : w.Nodup)
    (hlen : w.length ≤ Fintype.card α) (heven : Fintype.card α % 2 = 0) :
    OddSubwords (metric B p u v) id (w.map letter) := by
  intro c hc h3 ho
  obtain ⟨d, hcd, hd⟩ := hc
  obtain ⟨l, hl, hmap⟩ := List.sublist_map_iff.mp hd
  have hperm : c.Perm (l.map letter) := by simpa [hmap] using hcd.symm
  have hcLen := hperm.length_eq
  simp only [List.length_map] at hcLen
  have hlLen := hl.length_le
  simp only [List.map_id]
  have heq : prop (metric B p u v) c = prop (metric B p u v) (l.map letter) := by
    unfold prop total; rw [hperm.sum_eq]
  rw [heq]
  exact prop_ne_zero B p u v l (hw.sublist hl) (by omega) (by omega)

theorem root_oddReg (r : List α) (hr : r.Nodup)
    (hlen : r.length + 1 = Fintype.card α) (heven : Fintype.card α % 2 = 0) :
    OddReg (metric B p u v) (r.map letter ++ [parent]) := by
  intro c hc ho h3
  have hcLen := hc.sublist.length_le
  simp only [List.length_append, List.length_map, List.length_singleton] at hcLen
  obtain ⟨a,b,hab,ha,hb⟩ := List.sublist_append_iff.mp hc.sublist
  obtain ⟨l,hl,heq⟩ := List.sublist_map_iff.mp ha
  have hlnd := hr.sublist hl
  have hll := hl.length_le
  rcases List.sublist_singleton.mp hb with hb | hb
  · subst b
    have hcmap : c = l.map letter := by simpa [heq] using hab
    rw [hcmap]
    apply prop_ne_zero B p u v l hlnd
    · rw [hcmap, List.length_map] at h3; omega
    · rw [hcmap, List.length_map] at ho; omega
  · subst b
    have hcmap : c = l.map letter ++ [parent (K := K)] := by simpa [heq] using hab
    have hlenC : c.length = l.length + 1 := by simp [hcmap]
    rw [hcmap]
    unfold prop total
    rw [List.sum_append, List.sum_singleton, word_sum l hlnd]
    apply subset_parent_norm_ne_zero B p u v l.toFinset
    · rw [Finset.card_compl, List.toFinset_card_of_nodup hlnd]; omega
    · rw [Finset.card_compl, List.toFinset_card_of_nodup hlnd]; omega

end
end YMEYM.ConservingGramRegular
