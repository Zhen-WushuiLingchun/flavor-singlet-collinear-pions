import YMEYM.CyclicAnchorCoefficient103

/-! Literal three-factor Cauchy cuts indexed by their positive lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.CyclicGradient103

noncomputable section

variable {α K : Type*} [CommSemiring K]

abbrev TripleLengths := ℕ × ℕ × ℕ

def lengths3 (n : ℕ) : Finset TripleLengths :=
  let s := Finset.range (n+1)
  (s ×ˢ (s ×ˢ s)).filter fun k =>
    0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2 ∧
      k.1 + k.2.1 + k.2.2 = n

theorem mem_lengths3_iff (n a b c : ℕ) :
    (a,b,c) ∈ lengths3 n ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=n := by
  simp only [lengths3, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · tauto
  · intro h
    rcases h with ⟨ha,hb,hc,hs⟩
    exact ⟨⟨by omega,by omega,by omega⟩,ha,hb,hc,hs⟩

def threeParts (w : List α) (k : TripleLengths) : List (List α) :=
  [segment w 0 k.1,
   segment w k.1 k.2.1,
   segment w (k.1+k.2.1) k.2.2]

def threeLengths : List (List α) → TripleLengths
  | [a,b,c] => (a.length,b.length,c.length)
  | _ => (0,0,0)

theorem threeParts_mem (w : List α) {k : TripleLengths}
    (hk : k ∈ lengths3 w.length) : threeParts w k ∈ cutWords 3 w := by
  obtain ⟨a,b,c⟩ := k
  rw [mem_lengths3_iff] at hk
  obtain ⟨ha,hb,hc,hs⟩ := hk
  rw [mem_cutWords_iff]
  refine ⟨?_, ?_, by simp [threeParts]⟩
  · have hconcat := segment_concat w a b c 0 (by omega)
    simpa [threeParts, segment, List.append_assoc] using hconcat
  · intro z hz
    simp only [threeParts, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · have hlen := segment_length w 0 a (by omega)
      intro h; simp [h] at hlen; omega
    · have hlen := segment_length w a b (by omega)
      intro h; simp [h] at hlen; omega
    · have hlen := segment_length w (a+b) c (by omega)
      intro h; simp [h] at hlen; omega

theorem threeLengths_mem (w : List α) {q : List (List α)}
    (hq : q ∈ cutWords 3 w) : threeLengths q ∈ lengths3 w.length := by
  obtain ⟨hf,hne,h3⟩ := mem_cutWords_iff.mp hq
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp h3
  rw [mem_lengths3_iff]
  have ha : a ≠ [] := hne a (by simp)
  have hb : b ≠ [] := hne b (by simp)
  have hc : c ≠ [] := hne c (by simp)
  simp only [threeLengths,List.flatten_cons,List.flatten_nil,List.append_nil] at hf ⊢
  refine ⟨List.length_pos_iff.mpr ha,List.length_pos_iff.mpr hb,
    List.length_pos_iff.mpr hc,?_⟩
  rw [← hf]
  simp
  omega

theorem threeLengths_threeParts (w : List α) {k : TripleLengths}
    (hk : k ∈ lengths3 w.length) :
    threeLengths (threeParts w k) = k := by
  obtain ⟨a,b,c⟩ := k
  rw [mem_lengths3_iff] at hk
  obtain ⟨ha,hb,hc,hs⟩ := hk
  simp only [threeParts,threeLengths]
  rw [segment_length w 0 a (by omega),
    segment_length w a b (by omega),
    segment_length w (a+b) c (by omega)]

theorem threeParts_threeLengths (w : List α) {q : List (List α)}
    (hq : q ∈ cutWords 3 w) :
    threeParts w (threeLengths q) = q := by
  obtain ⟨hf,hne,h3⟩ := mem_cutWords_iff.mp hq
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp h3
  have hword : a++b++c=w := by
    simpa [List.append_assoc] using hf
  rw [← hword]
  simp only [threeLengths,threeParts]
  have h1 : segment (a++b++c) 0 a.length = a := by simp [segment]
  have h2 : segment (a++b++c) a.length b.length = b := by simp [segment]
  have h3 : segment (a++b++c) (a.length+b.length) c.length = c := by
    calc
      _ = segment ((a++b)++c) (a++b).length c.length := by
        simp [List.append_assoc]
      _ = c := by simp [segment]
  simp only [h1,h2,h3]

def tripleWeight (L : List α → K) (w : List α) (k : TripleLengths) : K :=
  ((threeParts w k).map L).prod

theorem cauchyCoeff_three_eq_lengths (L : List α → K) (w : List α) :
    cauchyCoeff 3 L w =
      ∑ k ∈ lengths3 w.length, tripleWeight L w k := by
  classical
  have hsum :
      (∑ q ∈ (cutWords 3 w).toFinset, (q.map L).prod) =
        ∑ k ∈ lengths3 w.length, tripleWeight L w k := by
    refine Finset.sum_nbij' threeLengths (threeParts w) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      exact threeLengths_mem w (List.mem_toFinset.mp hq)
    · intro k hk
      exact List.mem_toFinset.mpr (threeParts_mem w hk)
    · intro q hq
      exact threeParts_threeLengths w (List.mem_toFinset.mp hq)
    · intro k hk
      exact threeLengths_threeParts w hk
    · intro q hq
      simp only [tripleWeight,threeParts_threeLengths w (List.mem_toFinset.mp hq)]
  simpa only [cauchyCoeff,List.sum_toFinset _ (nodup_cutWords 3 w)] using hsum

end
end YMEYM.CyclicGradient103
