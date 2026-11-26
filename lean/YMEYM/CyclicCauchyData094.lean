import YMEYM.CyclicCauchyChoices094

/-! The two finite enumerations for the quartic Cauchy expansion. -/
set_option autoImplicit false
namespace YMEYM.CyclicCauchyData094

noncomputable section
open CayleyTrees ChiralAction CyclicK4Direct CyclicCauchyChoices094

variable {V : Type*}

/-- Primitive odd-block partitions used by the actual finite K coefficient. -/
def kParts (w : List V) : List (List (List V)) :=
  (splits w).filter fun p => p.length % 2 = 1 && p.all fun b => b.length % 2 = 1

theorem mem_kParts_iff {w : List V} {p : List (List V)} :
    p ∈ kParts w ↔ p.flatten = w ∧ (∀ b ∈ p, b ≠ []) ∧
      p.length % 2 = 1 ∧ ∀ b ∈ p, b.length % 2 = 1 := by
  simp only [kParts, List.mem_filter, mem_splits_iff, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  tauto

theorem nodup_kParts (w : List V) : (kParts w).Nodup :=
  (nodup_splits w).filter _

/-- Four nonempty consecutive K words in an unflattened source word. -/
def fourWords (w : List V) : List (List (List V)) :=
  (splits w).filter fun q => q.length = 4

theorem mem_fourWords_iff {w : List V} {q : List (List V)} :
    q ∈ fourWords w ↔ q.flatten = w ∧ (∀ b ∈ q, b ≠ []) ∧ q.length = 4 := by
  simp only [fourWords, List.mem_filter, mem_splits_iff, decide_eq_true_eq]
  tauto

theorem nodup_fourWords (w : List V) : (fourWords w).Nodup :=
  (nodup_splits w).filter _

theorem segment_length {p : List (List V)} {o l : ℕ}
    (h : o + l ≤ p.length) : (CyclicK4Direct.segment p o l).length = l := by
  simp only [CyclicK4Direct.segment, List.length_take, List.length_drop]
  omega

theorem segment_mem {p : List (List V)} {o l : ℕ} {b : List V}
    (h : b ∈ CyclicK4Direct.segment p o l) : b ∈ p := by
  exact ((List.take_sublist l (p.drop o)).trans (List.drop_sublist o p)).mem h

theorem segments_of_append (a b c d : List (List V)) :
    CyclicK4Direct.segment (a ++ b ++ c ++ d) 0 a.length = a ∧
    CyclicK4Direct.segment (a ++ b ++ c ++ d) a.length b.length = b ∧
    CyclicK4Direct.segment (a ++ b ++ c ++ d) (a.length + b.length) c.length = c ∧
    CyclicK4Direct.segment (a ++ b ++ c ++ d)
      (a.length + b.length + c.length) d.length = d := by
  constructor
  · simp [CyclicK4Direct.segment]
  constructor
  · simp [CyclicK4Direct.segment]
  constructor
  · calc
      CyclicK4Direct.segment (a ++ b ++ c ++ d) (a.length + b.length) c.length =
          CyclicK4Direct.segment ((a ++ b) ++ (c ++ d)) (a ++ b).length c.length := by
            simp [List.append_assoc]
      _ = c := by simp [CyclicK4Direct.segment]
  · calc
      CyclicK4Direct.segment (a ++ b ++ c ++ d)
          (a.length + b.length + c.length) d.length =
          CyclicK4Direct.segment ((a ++ b ++ c) ++ d)
            (a ++ b ++ c).length d.length := by simp [Nat.add_assoc]
      _ = d := by simp [CyclicK4Direct.segment]

/-- The four primitive-block groups selected by the four odd gaps. -/
def partSegments (p : List (List V)) (k : ℕ × ℕ × ℕ × ℕ) :
    List (List (List V)) :=
  [CyclicK4Direct.segment p 0 (gap1 k),
   CyclicK4Direct.segment p (gap1 k) (gap2 k),
   CyclicK4Direct.segment p (gap1 k + gap2 k) (gap3 k),
   CyclicK4Direct.segment p (gap1 k + gap2 k + gap3 k) (gap4 k)]

def wordSegments (p : List (List V)) (k : ℕ × ℕ × ℕ × ℕ) : List (List V) :=
  (partSegments p k).map List.flatten

theorem segment_concat_pure (p : List (List V)) (a b c d : ℕ)
    (h : a + b + c + d = p.length) :
    CyclicK4Direct.segment p 0 a ++ CyclicK4Direct.segment p a b ++
      CyclicK4Direct.segment p (a + b) c ++
        CyclicK4Direct.segment p (a + b + c) d = p := by
  have ht : (p.drop (a + b + c)).take d = p.drop (a + b + c) := by
    apply (List.take_eq_self_iff _).mpr
    simp only [List.length_drop]
    omega
  simp only [CyclicK4Direct.segment, List.drop_zero, ht, List.append_assoc]
  rw [List.drop_take_append_drop p (a + b) c]
  rw [List.drop_take_append_drop p a b]
  exact List.take_append_drop a p

theorem partSegments_flatten {p : List (List V)} {k : ℕ × ℕ × ℕ × ℕ}
    (hk : k ∈ Kset p.length) : (partSegments p k).flatten = p := by
  simp only [partSegments, List.flatten_cons, List.flatten_nil, List.append_nil]
  simpa only [List.append_assoc] using
    segment_concat_pure p (gap1 k) (gap2 k) (gap3 k) (gap4 k)
      (gaps_sum p.length k hk)

theorem segment_kParts {w : List V} {p : List (List V)}
    (hp : p ∈ srcSplits w) (o l : ℕ) (hbound : o + l ≤ p.length)
    (hodd : l % 2 = 1) :
    CyclicK4Direct.segment p o l ∈
      kParts (CyclicK4Direct.segment p o l).flatten := by
  rw [mem_kParts_iff]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro b hb
    exact (mem_srcSplits_iff.mp hp).2.1 b (segment_mem hb)
  · rw [segment_length hbound]
    exact hodd
  · intro b hb
    exact (mem_srcSplits_iff.mp hp).2.2.2.2 b (segment_mem hb)

theorem segment_flatten_ne_nil {w : List V} {p : List (List V)}
    (hp : p ∈ srcSplits w) (o l : ℕ) (hbound : o + l ≤ p.length)
    (hpos : 0 < l) : (CyclicK4Direct.segment p o l).flatten ≠ [] := by
  have hlen : (CyclicK4Direct.segment p o l).length = l := segment_length hbound
  cases hs : CyclicK4Direct.segment p o l with
  | nil => simp [hs] at hlen; omega
  | cons b bs =>
      apply List.flatten_ne_nil_iff.mpr
      refine ⟨b, by simp, ?_⟩
      have hbseg : b ∈ CyclicK4Direct.segment p o l := by rw [hs]; simp
      exact (mem_srcSplits_iff.mp hp).2.1 b (segment_mem hbseg)

theorem wordSegments_mem_fourWords {w : List V} {p : List (List V)}
    (hp : p ∈ srcSplits w) {k : ℕ × ℕ × ℕ × ℕ}
    (hk : k ∈ Kset p.length) : wordSegments p k ∈ fourWords w := by
  rw [mem_fourWords_iff]
  have hsum := gaps_sum p.length k hk
  have hflat := partSegments_flatten hk
  refine ⟨?_, ?_, by simp [wordSegments, partSegments]⟩
  · simpa [wordSegments, partSegments, List.append_assoc] using
      congrArg List.flatten hflat |>.trans (mem_srcSplits_iff.mp hp).1
  · intro b hb
    simp only [wordSegments, partSegments, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact segment_flatten_ne_nil hp 0 (gap1 k) (by omega) (by simp [gap1])
    · exact segment_flatten_ne_nil hp (gap1 k) (gap2 k) (by omega) (by simp [gap2])
    · exact segment_flatten_ne_nil hp (gap1 k + gap2 k) (gap3 k)
        (by omega) (by simp [gap3])
    · exact segment_flatten_ne_nil hp (gap1 k + gap2 k + gap3 k) (gap4 k)
        (by omega) (by simp [gap4])

theorem partSegments_mem_choices {w : List V} {p : List (List V)}
    (hp : p ∈ srcSplits w) {k : ℕ × ℕ × ℕ × ℕ}
    (hk : k ∈ Kset p.length) :
    partSegments p k ∈ choices kParts (wordSegments p k) := by
  rw [mem_choices_iff]
  have hsum := gaps_sum p.length k hk
  change List.Forall₂ (fun a b => b ∈ kParts a)
    [(CyclicK4Direct.segment p 0 (gap1 k)).flatten,
     (CyclicK4Direct.segment p (gap1 k) (gap2 k)).flatten,
     (CyclicK4Direct.segment p (gap1 k + gap2 k) (gap3 k)).flatten,
     (CyclicK4Direct.segment p (gap1 k + gap2 k + gap3 k) (gap4 k)).flatten]
    [CyclicK4Direct.segment p 0 (gap1 k),
     CyclicK4Direct.segment p (gap1 k) (gap2 k),
     CyclicK4Direct.segment p (gap1 k + gap2 k) (gap3 k),
     CyclicK4Direct.segment p (gap1 k + gap2 k + gap3 k) (gap4 k)]
  exact List.Forall₂.cons
      (segment_kParts hp 0 (gap1 k) (by omega) (by simp [gap1]))
      (List.Forall₂.cons
        (segment_kParts hp (gap1 k) (gap2 k) (by omega) (by simp [gap2]))
        (List.Forall₂.cons
          (segment_kParts hp (gap1 k + gap2 k) (gap3 k) (by omega) (by simp [gap3]))
          (List.Forall₂.cons
            (segment_kParts hp (gap1 k + gap2 k + gap3 k) (gap4 k)
              (by omega) (by simp [gap4])) List.Forall₂.nil)))

theorem four_kParts_mem_srcSplits {w : List V}
    {a b c d : List (List V)}
    (ha : a ∈ kParts a.flatten) (hb : b ∈ kParts b.flatten)
    (hc : c ∈ kParts c.flatten) (hd : d ∈ kParts d.flatten)
    (hword : a.flatten ++ b.flatten ++ c.flatten ++ d.flatten = w) :
    a ++ b ++ c ++ d ∈ srcSplits w := by
  rw [mem_srcSplits_iff]
  have ha' := mem_kParts_iff.mp ha
  have hb' := mem_kParts_iff.mp hb
  have hc' := mem_kParts_iff.mp hc
  have hd' := mem_kParts_iff.mp hd
  refine ⟨by simpa [List.append_assoc] using hword, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact ha'.2.1 x hx
    · exact hb'.2.1 x hx
    · exact hc'.2.1 x hx
    · exact hd'.2.1 x hx
  · simp only [List.length_append]
    omega
  · simp only [List.length_append]
    omega
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact ha'.2.2.2 x hx
    · exact hb'.2.2.2 x hx
    · exact hc'.2.2.2 x hx
    · exact hd'.2.2.2 x hx

def kOfParts (a b c d : List (List V)) : ℕ × ℕ × ℕ × ℕ :=
  (a.length / 2, b.length / 2, c.length / 2, d.length / 2)

theorem kOfParts_mem_Kset {a b c d : List (List V)}
    (ha : a ∈ kParts a.flatten) (hb : b ∈ kParts b.flatten)
    (hc : c ∈ kParts c.flatten) (hd : d ∈ kParts d.flatten) :
    kOfParts a b c d ∈ Kset (a ++ b ++ c ++ d).length := by
  rw [mem_Kset_iff]
  simp only [kOfParts, List.length_append]
  have ha' := (mem_kParts_iff.mp ha).2.2.1
  have hb' := (mem_kParts_iff.mp hb).2.2.1
  have hc' := (mem_kParts_iff.mp hc).2.2.1
  have hd' := (mem_kParts_iff.mp hd).2.2.1
  omega

theorem partSegments_of_parts {a b c d : List (List V)}
    (ha : a ∈ kParts a.flatten) (hb : b ∈ kParts b.flatten)
    (hc : c ∈ kParts c.flatten) (hd : d ∈ kParts d.flatten) :
    partSegments (a ++ b ++ c ++ d) (kOfParts a b c d) = [a, b, c, d] := by
  have ha' := (mem_kParts_iff.mp ha).2.2.1
  have hb' := (mem_kParts_iff.mp hb).2.2.1
  have hc' := (mem_kParts_iff.mp hc).2.2.1
  have hd' := (mem_kParts_iff.mp hd).2.2.1
  have h1 : gap1 (kOfParts a b c d) = a.length := by simp only [gap1, kOfParts]; omega
  have h2 : gap2 (kOfParts a b c d) = b.length := by simp only [gap2, kOfParts]; omega
  have h3 : gap3 (kOfParts a b c d) = c.length := by simp only [gap3, kOfParts]; omega
  have h4 : gap4 (kOfParts a b c d) = d.length := by simp only [gap4, kOfParts]; omega
  simp only [partSegments, h1, h2, h3, h4]
  rcases segments_of_append a b c d with ⟨hsa, hsb, hsc, hsd⟩
  simp only [hsa, hsb, hsc, hsd]

theorem choices_kParts_properties {q : List (List V)} {ps : List (List (List V))}
    (hps : ps ∈ choices kParts q) :
    q = ps.map List.flatten ∧ ∀ r ∈ ps, r ∈ kParts r.flatten := by
  have hrel := (mem_choices_iff kParts q ps).mp hps
  induction hrel with
  | nil => simp
  | @cons w r qs rs hr hrs ih =>
      obtain ⟨hmap, hall⟩ := ih ((mem_choices_iff kParts qs rs).mpr hrs)
      have hrflat := (mem_kParts_iff.mp hr).1
      constructor
      · simp [hrflat, hmap]
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simpa [hrflat] using hr
        · exact hall x hx

theorem choices_kParts_length {q : List (List V)} {ps : List (List (List V))}
    (hps : ps ∈ choices kParts q) : ps.length = q.length :=
  ((mem_choices_iff kParts q ps).mp hps).length_eq.symm

section Actual

variable {K : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (P : V)

/-- The genuinely unflattened fourfold product: four nonempty consecutive
words, each weighted by its actual finite Cayley `Kcoeff`. -/
def unflattenedK4 (w : List V) : K :=
  ((fourWords w).map fun q => (q.map (Kcoeff B P)).prod).sum

theorem Kcoeff_eq_kParts_sum (w : List V) :
    Kcoeff B P w = ((kParts w).map (KwordTerm B P)).sum := rfl

/-- Expand the actual four-factor product without identifying distinct
position choices that happen to have equal momentum sums. -/
theorem unflattenedK4_eq_choices (w : List V) :
    unflattenedK4 B P w =
      ((fourWords w).map fun q =>
        ((choices kParts q).map fun ps =>
          (ps.map (KwordTerm B P)).prod).sum).sum := by
  unfold unflattenedK4
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [sum_choices_prod]
  simp only [← Kcoeff_eq_kParts_sum]

/-- The positional cyclic rotation sum of the unflattened quartic. -/
def cyclicUnflattenedK4 (w : List V) : K :=
  ((List.range w.length).map fun j => unflattenedK4 B P (w.rotate j)).sum

theorem cyclicUnflattenedK4_eq_choices (w : List V) :
    cyclicUnflattenedK4 B P w =
      ((List.range w.length).map fun j =>
        ((fourWords (w.rotate j)).map fun q =>
          ((choices kParts q).map fun ps =>
            (ps.map (KwordTerm B P)).prod).sum).sum).sum := by
  unfold cyclicUnflattenedK4
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  exact unflattenedK4_eq_choices B P (w.rotate j)

end Actual

end
end YMEYM.CyclicCauchyData094
