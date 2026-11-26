import YMEYM.CyclicLengthMarks103

/-! The actual four nonempty consecutive Cauchy cuts are uniquely indexed
by their four positive lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.CyclicGradient103
noncomputable section
open CayleyTrees

variable {α K : Type*} [CommSemiring K]

def segment (w : List α) (o l : ℕ) : List α := (w.drop o).take l

def fourParts (w : List α) (k : FourLengths) : List (List α) :=
  [segment w 0 k.1,
    segment w k.1 k.2.1,
    segment w (k.1 + k.2.1) k.2.2.1,
    segment w (k.1 + k.2.1 + k.2.2.1) k.2.2.2]

def partsLengths : List (List α) → FourLengths
  | [a,b,c,d] => (a.length,b.length,c.length,d.length)
  | _ => (0,0,0,0)

theorem segment_length (w : List α) (o l : ℕ) (h : o + l ≤ w.length) :
    (segment w o l).length = l := by
  simp [segment, List.length_take, List.length_drop]
  omega

theorem segment_concat (w : List α) (a b c d : ℕ)
    (h : a+b+c+d=w.length) :
    segment w 0 a ++ segment w a b ++
      segment w (a+b) c ++ segment w (a+b+c) d = w := by
  have ht : (w.drop (a+b+c)).take d = w.drop (a+b+c) := by
    apply (List.take_eq_self_iff _).mpr
    simp only [List.length_drop]
    omega
  simp only [segment, List.drop_zero, ht, List.append_assoc]
  rw [List.drop_take_append_drop w (a+b) c]
  rw [List.drop_take_append_drop w a b]
  exact List.take_append_drop a w

theorem fourParts_mem (w : List α) {k : FourLengths}
    (hk : k ∈ lengths4 w.length) : fourParts w k ∈ cutWords 4 w := by
  obtain ⟨a,b,c,d⟩ := k
  rw [mem_lengths4_iff] at hk
  obtain ⟨ha,hb,hc,hd,hs⟩ := hk
  rw [mem_cutWords_iff]
  refine ⟨?_, ?_, by simp [fourParts]⟩
  · simpa [fourParts, List.append_assoc] using segment_concat w a b c d hs
  · intro z hz
    simp only [fourParts, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · have hlen := segment_length w 0 a (by omega)
      intro h; simp [h] at hlen; omega
    · have hlen := segment_length w a b (by omega)
      intro h; simp [h] at hlen; omega
    · have hlen := segment_length w (a+b) c (by omega)
      intro h; simp [h] at hlen; omega
    · have hlen := segment_length w (a+b+c) d (by omega)
      intro h; simp [h] at hlen; omega

theorem partsLengths_mem (w : List α) {q : List (List α)}
    (hq : q ∈ cutWords 4 w) : partsLengths q ∈ lengths4 w.length := by
  obtain ⟨hf,hne,h4⟩ := mem_cutWords_iff.mp hq
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp h4
  rw [mem_lengths4_iff]
  have ha : a ≠ [] := hne a (by simp)
  have hb : b ≠ [] := hne b (by simp)
  have hc : c ≠ [] := hne c (by simp)
  have hd : d ≠ [] := hne d (by simp)
  simp only [partsLengths, List.flatten_cons, List.flatten_nil,
    List.append_nil] at hf ⊢
  refine ⟨List.length_pos_iff.mpr ha, List.length_pos_iff.mpr hb,
    List.length_pos_iff.mpr hc, List.length_pos_iff.mpr hd, ?_⟩
  rw [← hf]
  simp
  omega

theorem partsLengths_fourParts (w : List α) {k : FourLengths}
    (hk : k ∈ lengths4 w.length) : partsLengths (fourParts w k) = k := by
  obtain ⟨a,b,c,d⟩ := k
  rw [mem_lengths4_iff] at hk
  obtain ⟨ha,hb,hc,hd,hs⟩ := hk
  simp only [fourParts, partsLengths]
  rw [segment_length w 0 a (by omega),
    segment_length w a b (by omega),
    segment_length w (a+b) c (by omega),
    segment_length w (a+b+c) d (by omega)]

theorem fourParts_partsLengths (w : List α) {q : List (List α)}
    (hq : q ∈ cutWords 4 w) : fourParts w (partsLengths q) = q := by
  obtain ⟨hf,hne,h4⟩ := mem_cutWords_iff.mp hq
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp h4
  have hword : a ++ b ++ c ++ d = w := by
    simpa [List.append_assoc] using hf
  rw [← hword]
  simp only [partsLengths, fourParts]
  have h1 : segment (a ++ b ++ c ++ d) 0 a.length = a := by
    simp [segment]
  have h2 : segment (a ++ b ++ c ++ d) a.length b.length = b := by
    simp [segment]
  have h3 : segment (a ++ b ++ c ++ d) (a.length+b.length) c.length = c := by
    calc
      _ = segment ((a++b)++(c++d)) (a++b).length c.length := by
        simp [List.append_assoc]
      _ = c := by simp [segment]
  have h4 : segment (a ++ b ++ c ++ d)
      (a.length+b.length+c.length) d.length = d := by
    calc
      _ = segment ((a++b++c)++d) (a++b++c).length d.length := by
        simp [Nat.add_assoc]
      _ = d := by simp [segment]
  simp only [h1,h2,h3,h4]

def lengthWeight (L : List α → K) (w : List α) (k : FourLengths) : K :=
  ((fourParts w k).map L).prod

theorem cauchyCoeff_four_eq_lengths (L : List α → K) (w : List α) :
    cauchyCoeff 4 L w =
      ∑ k ∈ lengths4 w.length, lengthWeight L w k := by
  classical
  have hsum :
      (∑ q ∈ (cutWords 4 w).toFinset, (q.map L).prod) =
        ∑ k ∈ lengths4 w.length, lengthWeight L w k := by
    refine Finset.sum_nbij' partsLengths (fourParts w) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      exact partsLengths_mem w (List.mem_toFinset.mp hq)
    · intro k hk
      exact List.mem_toFinset.mpr (fourParts_mem w hk)
    · intro q hq
      exact fourParts_partsLengths w (List.mem_toFinset.mp hq)
    · intro k hk
      exact partsLengths_fourParts w hk
    · intro q hq
      simp only [lengthWeight, fourParts_partsLengths w (List.mem_toFinset.mp hq)]
  simpa only [cauchyCoeff, List.sum_toFinset _ (nodup_cutWords 4 w)] using hsum

end
end YMEYM.CyclicGradient103
