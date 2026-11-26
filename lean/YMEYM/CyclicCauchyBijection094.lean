import YMEYM.CyclicCauchyData094

/-! The positional fourfold Cauchy reindexing. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace YMEYM.CyclicCauchyBijection094

noncomputable section
open CayleyTrees ChiralAction CyclicK4Direct CyclicCauchyChoices094 CyclicCauchyData094

variable {V : Type*}

abbrev RawKey (V : Type*) := List (List V) × List (List (List V))
abbrev FlatKey (V : Type*) := List (List V) × (ℕ × ℕ × ℕ × ℕ)

/-- The outer four-word cut together with one primitive partition of each word. -/
def rawIndices (w : List V) : List (RawKey V) :=
  (fourWords w).flatMap fun q =>
    (choices kParts q).map fun ps => (q, ps)

/-- The source partition together with its four odd gap lengths. -/
def flatIndices (w : List V) : List (FlatKey V) :=
  (srcSplits w).flatMap fun p =>
    (Kset p.length).toList.map fun k => (p, k)

theorem mem_rawIndices_iff {w : List V} {q : List (List V)}
    {ps : List (List (List V))} :
    (q, ps) ∈ rawIndices w ↔ q ∈ fourWords w ∧ ps ∈ choices kParts q := by
  simp [rawIndices, List.mem_flatMap, and_comm]

theorem mem_flatIndices_iff {w : List V} {p : List (List V)}
    {k : ℕ × ℕ × ℕ × ℕ} :
    (p, k) ∈ flatIndices w ↔ p ∈ srcSplits w ∧ k ∈ Kset p.length := by
  simp only [flatIndices, List.mem_flatMap, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨p', hp', k', hk', heq⟩
    have hppeq : p' = p := congrArg Prod.fst heq
    have hkkeq : k' = k := congrArg Prod.snd heq
    subst p'
    subst k'
    exact ⟨hp', hk'⟩
  · rintro ⟨hp, hk⟩
    exact ⟨p, hp, k, hk, rfl⟩

theorem nodup_rawIndices (w : List V) : (rawIndices w).Nodup := by
  classical
  unfold rawIndices
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => (nodup_choices kParts (fun x => nodup_kParts x) q).map ?_, ?_⟩
  · intro x y hxy
    exact (Prod.mk.inj hxy).2
  · refine (nodup_fourWords w).pairwise_of_forall_ne fun q _ q' _ hne => ?_
    intro z hz hz'
    obtain ⟨ps, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨ps', _, heq⟩ := List.mem_map.mp hz'
    exact hne (Prod.mk.inj heq.symm).1

theorem nodup_flatIndices (w : List V) : (flatIndices w).Nodup := by
  classical
  unfold flatIndices
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => (Kset p.length).nodup_toList.map ?_, ?_⟩
  · intro x y hxy
    exact (Prod.mk.inj hxy).2
  · refine (nodup_srcSplits w).pairwise_of_forall_ne fun p _ p' _ hne => ?_
    intro z hz hz'
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
    obtain ⟨k', _, heq⟩ := List.mem_map.mp hz'
    exact hne (Prod.mk.inj heq.symm).1

def kOfChoice : List (List (List V)) → ℕ × ℕ × ℕ × ℕ
  | [a, b, c, d] => kOfParts a b c d
  | _ => (0, 0, 0, 0)

def flatOfRaw (x : RawKey V) : FlatKey V :=
  (x.2.flatten, kOfChoice x.2)

def rawOfFlat (x : FlatKey V) : RawKey V :=
  (wordSegments x.1 x.2, partSegments x.1 x.2)

theorem raw_mem_to_flat_mem {w : List V} {x : RawKey V}
    (hx : x ∈ rawIndices w) : flatOfRaw x ∈ flatIndices w := by
  rcases x with ⟨q, ps⟩
  obtain ⟨hq, hps⟩ := mem_rawIndices_iff.mp hx
  obtain ⟨hmap, hall⟩ := choices_kParts_properties hps
  have hlen : ps.length = 4 := (choices_kParts_length hps).trans
    (mem_fourWords_iff.mp hq).2.2
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
  have ha : a ∈ kParts a.flatten := hall a (by simp)
  have hb : b ∈ kParts b.flatten := hall b (by simp)
  have hc : c ∈ kParts c.flatten := hall c (by simp)
  have hd : d ∈ kParts d.flatten := hall d (by simp)
  have hword : a.flatten ++ b.flatten ++ c.flatten ++ d.flatten = w := by
    simpa [hmap, List.append_assoc] using (mem_fourWords_iff.mp hq).1
  have hflat : flatOfRaw (q, [a, b, c, d]) =
      (a ++ b ++ c ++ d, kOfParts a b c d) := by
    simp [flatOfRaw, kOfChoice, List.append_assoc]
  rw [hflat, mem_flatIndices_iff]
  exact ⟨four_kParts_mem_srcSplits ha hb hc hd hword,
    kOfParts_mem_Kset ha hb hc hd⟩

theorem flat_mem_to_raw_mem {w : List V} {x : FlatKey V}
    (hx : x ∈ flatIndices w) : rawOfFlat x ∈ rawIndices w := by
  rcases x with ⟨p, k⟩
  obtain ⟨hp, hk⟩ := mem_flatIndices_iff.mp hx
  rw [mem_rawIndices_iff]
  exact ⟨wordSegments_mem_fourWords hp hk, partSegments_mem_choices hp hk⟩

theorem kOfChoice_partSegments {p : List (List V)} {k : ℕ × ℕ × ℕ × ℕ}
    (hk : k ∈ Kset p.length) : kOfChoice (partSegments p k) = k := by
  have hsum := gaps_sum p.length k hk
  have h1 : (CyclicK4Direct.segment p 0 (gap1 k)).length = gap1 k :=
    segment_length (by omega)
  have h2 : (CyclicK4Direct.segment p (gap1 k) (gap2 k)).length = gap2 k :=
    segment_length (by omega)
  have h3 : (CyclicK4Direct.segment p (gap1 k + gap2 k) (gap3 k)).length = gap3 k :=
    segment_length (by omega)
  have h4 : (CyclicK4Direct.segment p (gap1 k + gap2 k + gap3 k) (gap4 k)).length = gap4 k :=
    segment_length (by omega)
  rcases k with ⟨k1, k2, k3, k4⟩
  simp only [kOfChoice, partSegments, kOfParts]
  rw [h1, h2, h3, h4]
  simp only [gap1, gap2, gap3, gap4]
  have hdiv (n : ℕ) : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

theorem flat_roundtrip {w : List V} {x : FlatKey V}
    (hx : x ∈ flatIndices w) : flatOfRaw (rawOfFlat x) = x := by
  rcases x with ⟨p, k⟩
  obtain ⟨hp, hk⟩ := mem_flatIndices_iff.mp hx
  simp only [flatOfRaw, rawOfFlat, partSegments_flatten hk,
    kOfChoice_partSegments hk]

theorem raw_roundtrip {w : List V} {x : RawKey V}
    (hx : x ∈ rawIndices w) : rawOfFlat (flatOfRaw x) = x := by
  rcases x with ⟨q, ps⟩
  obtain ⟨hq, hps⟩ := mem_rawIndices_iff.mp hx
  obtain ⟨hmap, hall⟩ := choices_kParts_properties hps
  have hlen : ps.length = 4 := (choices_kParts_length hps).trans
    (mem_fourWords_iff.mp hq).2.2
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
  have ha : a ∈ kParts a.flatten := hall a (by simp)
  have hb : b ∈ kParts b.flatten := hall b (by simp)
  have hc : c ∈ kParts c.flatten := hall c (by simp)
  have hd : d ∈ kParts d.flatten := hall d (by simp)
  have hparts := partSegments_of_parts ha hb hc hd
  have hwords : wordSegments (a ++ b ++ c ++ d) (kOfParts a b c d) = q := by
    rw [wordSegments, hparts]
    exact hmap.symm
  simp only [rawOfFlat, flatOfRaw, kOfChoice, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  simp only [← List.append_assoc, hparts, hwords]

section Weights

variable {K : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (P : V)

def rawWeight (x : RawKey V) : K :=
  (x.2.map (KwordTerm B P)).prod

def flatWeight (x : FlatKey V) : K :=
  ((partSegments x.1 x.2).map (KwordTerm B P)).prod

theorem rawWeight_eq_flatWeight {w : List V} {x : RawKey V}
    (hx : x ∈ rawIndices w) :
    rawWeight B P x = flatWeight B P (flatOfRaw x) := by
  rcases x with ⟨q, ps⟩
  obtain ⟨hq, hps⟩ := mem_rawIndices_iff.mp hx
  obtain ⟨_, hall⟩ := choices_kParts_properties hps
  have hlen : ps.length = 4 := (choices_kParts_length hps).trans
    (mem_fourWords_iff.mp hq).2.2
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
  have ha : a ∈ kParts a.flatten := hall a (by simp)
  have hb : b ∈ kParts b.flatten := hall b (by simp)
  have hc : c ∈ kParts c.flatten := hall c (by simp)
  have hd : d ∈ kParts d.flatten := hall d (by simp)
  have hflat : flatOfRaw (q, [a, b, c, d]) =
      (a ++ b ++ c ++ d, kOfParts a b c d) := by
    simp [flatOfRaw, kOfChoice, List.append_assoc]
  rw [hflat]
  simp only [rawWeight, flatWeight, partSegments_of_parts ha hb hc hd]

theorem sum_raw_eq_sum_flat (w : List V) :
    ((rawIndices w).map (rawWeight B P)).sum =
      ((flatIndices w).map (flatWeight B P)).sum := by
  classical
  have hbij :
      (∑ x ∈ (rawIndices w).toFinset, rawWeight B P x) =
        ∑ x ∈ (flatIndices w).toFinset, flatWeight B P x := by
    refine Finset.sum_nbij' flatOfRaw rawOfFlat ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact List.mem_toFinset.mpr (raw_mem_to_flat_mem (List.mem_toFinset.mp hx))
    · intro x hx
      exact List.mem_toFinset.mpr (flat_mem_to_raw_mem (List.mem_toFinset.mp hx))
    · intro x hx
      exact raw_roundtrip (List.mem_toFinset.mp hx)
    · intro x hx
      exact flat_roundtrip (List.mem_toFinset.mp hx)
    · intro x hx
      exact rawWeight_eq_flatWeight B P (List.mem_toFinset.mp hx)
  simpa only [List.sum_toFinset _ (nodup_rawIndices w),
    List.sum_toFinset _ (nodup_flatIndices w)] using hbij

end Weights

end
end YMEYM.CyclicCauchyBijection094
