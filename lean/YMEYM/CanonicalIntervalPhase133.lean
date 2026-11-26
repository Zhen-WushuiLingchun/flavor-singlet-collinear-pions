import YMEYM.CanonicalRowSupport132

/-!
# Component 133: interval support and the literal 029 phase

The table `s : ℕ → ℕ → K` is arbitrary, including nonsymmetric tables.  The reference
constant `intervalL` is explicitly evaluated from the 029 exponent at the right endpoint
`v`.  `interval_phase` is an off-cut equality for supported words; it assumes neither a
phase equality nor a periodic cut relation.  `interval_phase_111` identifies its local
inversion with the literal 111 pair-list exponent.  No amplitude or physical residue
is claimed here.
-/

set_option autoImplicit false

namespace YMEYM.CanonicalIntervalPhase133

open YMEYM.DiskKernelRows
open YMEYM.BraidedShuffleCoefficient102
open YMEYM.CanonicalRowSupport132

private theorem shuffle_nil_left {α : Type*} (V : List α) :
    IsListShuffle [] V V := by
  induction V with
  | nil => exact IsListShuffle.nil
  | cons x V ih => exact IsListShuffle.takeRight x ih

private theorem shuffle_nil_right {α : Type*} (U : List α) :
    IsListShuffle U [] U := by
  induction U with
  | nil => exact IsListShuffle.nil
  | cons x U ih => exact IsListShuffle.takeLeft x ih

theorem shuffle_of_mem {α : Type*} :
    ∀ (U V P : List α), P ∈ shuffles U V → IsListShuffle U V P := by
  intro U
  induction U with
  | nil =>
      intro V P h
      simp only [shuffles_nil_left, List.mem_singleton] at h
      subst P
      exact shuffle_nil_left V
  | cons x U ih =>
      intro V
      induction V with
      | nil =>
          intro P h
          simp only [shuffles_nil_right, List.mem_singleton] at h
          subst P
          exact shuffle_nil_right (x :: U)
      | cons y V ihV =>
          intro P h
          rw [shuffles_cons_cons, List.mem_append] at h
          rcases h with h | h
          · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
            exact IsListShuffle.takeLeft x (ih _ _ hQ)
          · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
            exact IsListShuffle.takeRight y (ihV _ hQ)

theorem mem_shuffles_of_shuffle {α : Type*} {U V P : List α}
    (h : IsListShuffle U V P) : P ∈ shuffles U V := by
  induction h with
  | nil => simp
  | @takeLeft U W P x h ih =>
      cases W with
      | nil =>
          simp only [shuffles_nil_right, List.mem_singleton] at ih ⊢
          rw [ih]
      | cons y ys =>
          rw [shuffles_cons_cons, List.mem_append]
          exact Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩)
  | @takeRight U W P x h ih =>
      cases U with
      | nil =>
          simp only [shuffles_nil_left, List.mem_singleton] at ih ⊢
          rw [ih]
      | cons y ys =>
          rw [shuffles_cons_cons, List.mem_append]
          exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

theorem mem_shuffles_iff_shuffle {α : Type*} (U V P : List α) :
    P ∈ shuffles U V ↔ IsListShuffle U V P :=
  ⟨shuffle_of_mem U V P, mem_shuffles_of_shuffle⟩

theorem shuffle_append {α : Type*} {U₁ V₁ P₁ U₂ V₂ P₂ : List α}
    (h₁ : IsListShuffle U₁ V₁ P₁) (h₂ : IsListShuffle U₂ V₂ P₂) :
    IsListShuffle (U₁ ++ U₂) (V₁ ++ V₂) (P₁ ++ P₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | takeLeft x h ih =>
      simpa only [List.cons_append] using IsListShuffle.takeLeft x ih
  | takeRight x h ih =>
      simpa only [List.cons_append] using IsListShuffle.takeRight x ih

def interval (u v : ℕ) : List ℕ := List.range' u (v + 1 - u)
def outerLow (u : ℕ) : List ℕ := List.range' 2 (u - 2)
def outerHigh (n v : ℕ) : List ℕ := (List.range' (v + 1) (n - 2 - v)).reverse
def innerLow (u l : ℕ) : List ℕ := List.range' u (l - u)
def innerHigh (l v : ℕ) : List ℕ := (List.range' (l + 1) (v - l)).reverse

theorem lower_split (u l : ℕ) (hu : 2 ≤ u) (hul : u ≤ l) :
    lowerBlock l = outerLow u ++ innerLow u l := by
  unfold lowerBlock outerLow innerLow
  have hstart : 2 + (u - 2) = u := by omega
  have hcount : (u - 2) + (l - u) = l - 2 := by omega
  calc
    List.range' 2 (l - 2) = List.range' 2 ((u - 2) + (l - u)) := by rw [hcount]
    _ = List.range' 2 (u - 2) ++ List.range' (2 + (u - 2)) (l - u) :=
      (List.range'_append_1).symm
    _ = List.range' 2 (u - 2) ++ List.range' u (l - u) := by rw [hstart]

theorem upper_split (n l v : ℕ) (hlv : l ≤ v) (hvn : v ≤ n - 2) :
    upperBlock n l = outerHigh n v ++ innerHigh l v := by
  unfold upperBlock outerHigh innerHigh
  have hstart : l + 1 + (v - l) = v + 1 := by omega
  have hcount : (v - l) + (n - 2 - v) = n - 2 - l := by omega
  have hsplit :
      List.range' (l + 1) (n - 2 - l) =
        List.range' (l + 1) (v - l) ++ List.range' (v + 1) (n - 2 - v) := by
    calc
      _ = List.range' (l + 1) ((v - l) + (n - 2 - v)) := by rw [hcount]
      _ = List.range' (l + 1) (v - l) ++
          List.range' (l + 1 + (v - l)) (n - 2 - v) := (List.range'_append_1).symm
      _ = _ := by rw [hstart]
  rw [hsplit, List.reverse_append]

theorem interval_split (u l v : ℕ) (hul : u ≤ l) (hlv : l ≤ v) :
    interval u v = innerLow u l ++ [l] ++ (innerHigh l v).reverse := by
  unfold interval innerLow innerHigh
  have hstart : u + (l - u) = l := by omega
  have hcount : (l - u) + (v + 1 - l) = v + 1 - u := by omega
  have hsplit :
      List.range' u (v + 1 - u) =
        List.range' u (l - u) ++ List.range' l (v + 1 - l) := by
    calc
      _ = List.range' u ((l - u) + (v + 1 - l)) := by rw [hcount]
      _ = List.range' u (l - u) ++ List.range' (u + (l - u)) (v + 1 - l) :=
        (List.range'_append_1).symm
      _ = _ := by rw [hstart]
  have hc : 1 + (v - l) = v + 1 - l := by omega
  have hsplit2 :
      List.range' l (v + 1 - l) = [l] ++ List.range' (l + 1) (v - l) := by
    calc
      _ = List.range' l (1 + (v - l)) := by rw [hc]
      _ = List.range' l 1 ++ List.range' (l + 1) (v - l) := by
        simpa using (List.range'_append_1 (s := l) (m := 1) (n := v - l)).symm
      _ = _ := rfl
  rw [hsplit, hsplit2]
  simp [List.append_assoc]

theorem support_append (n u l v : ℕ) (hu : 2 ≤ u) (hul : u ≤ l)
    (hlv : l ≤ v) (hvn : v ≤ n - 2)
    (β P : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (hP : P ∈ shuffles (innerLow u l) (innerHigh l v)) :
    β ++ P ++ [l] ∈ orderings n l := by
  have h : β ++ P ∈ shuffles (lowerBlock l) (upperBlock n l) := by
    rw [lower_split u l hu hul, upper_split n l v hlv hvn]
    exact mem_shuffles_of_shuffle
      (shuffle_append (shuffle_of_mem _ _ _ hβ) (shuffle_of_mem _ _ _ hP))
  exact List.mem_map.mpr ⟨β ++ P, h, rfl⟩

theorem interval_suffix_perm (u l v : ℕ) (hul : u ≤ l) (hlv : l ≤ v)
    (P : List ℕ) (hP : P ∈ shuffles (innerLow u l) (innerHigh l v)) :
    (P ++ [l]).Perm (interval u v) := by
  let A := innerLow u l
  let H := innerHigh l v
  have hperm : P.Perm (A ++ H) := perm_of_mem_shuffles A H P hP
  have hrev : H.Perm H.reverse := (List.reverse_perm H).symm
  have hmid1 : ((A ++ H) ++ [l]).Perm (A ++ (l :: H)) := by
    rw [List.append_assoc]
    exact List.Perm.append_left A (by
      simpa only [List.singleton_append] using
        (List.perm_append_comm (l₁ := H) (l₂ := [l])))
  have hmid2 : (A ++ (l :: H)).Perm (A ++ (l :: H.reverse)) :=
    List.Perm.append_left A (hrev.cons l)
  have hgoal : A ++ (l :: H.reverse) = interval u v := by
    rw [interval_split u l v hul hlv]
    change A ++ l :: H.reverse = (A ++ [l]) ++ H.reverse
    rw [List.append_assoc]
    rfl
  rw [← hgoal]
  exact ((hperm.append_right [l]).trans hmid1).trans hmid2

theorem eta_interval_factor (n l v : ℕ) (hl : l ∈ hardLabels n)
    (hlv : l ≤ v) (hvn : v ≤ n - 2) :
    eta n l = (-1 : ℤ) ^ (n - 2 - v) * (-1 : ℤ) ^ (v - l) := by
  rw [eta_eq_neg_one_pow_upper_length n l hl]
  simp only [upperBlock, List.length_reverse, List.length_range']
  have hsum : n - 2 - l = (n - 2 - v) + (v - l) := by omega
  rw [hsum, pow_add]

theorem eta_split_cut_factor (n u l v : ℕ) (hl : l ∈ hardLabels n)
    (hul : u ≤ l) (hlv : l ≤ v) (hvn : v ≤ n - 2) :
    eta n l =
      (-1 : ℤ) ^ (n - 2 - v) *
      (-1 : ℤ) ^ ((v - u + 1) - (l - u + 1)) := by
  have hpar : (v - u + 1) - (l - u + 1) = v - l := by omega
  rw [hpar]
  exact eta_interval_factor n l v hl hlv hvn

theorem pair_flatten (m : ℕ) :
    ((List.range m).flatMap fun k => [3 + 2 * k, 4 + 2 * k]) =
      List.range' 3 (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hlast : [3 + 2 * m, 4 + 2 * m] = List.range' (3 + 2 * m) 2 := by
        simp [List.range']
        omega
      rw [hlast, List.range'_append_1]
      congr 1

section Phase

variable {K : Type*} [Field K]

def signedQ (l : ℕ) (q : ℕ → K) (i : ℕ) : K :=
  if i < l then -q i else if i = l then -(-1 : K) ^ l * q i else q i

theorem odd_pair_sign (l k : ℕ) (q : ℕ → K) :
    (if l ≤ 3 + 2 * k then (1 : K) else -1) *
      (q (3 + 2 * k) + q (4 + 2 * k)) =
      signedQ l q (3 + 2 * k) + signedQ l q (4 + 2 * k) := by
  let j := 3 + 2 * k
  have hj : j = 3 + 2 * k := rfl
  have hj1 : 4 + 2 * k = j + 1 := by omega
  rw [hj1]
  change (if l ≤ j then (1 : K) else -1) * (q j + q (j + 1)) =
    signedQ l q j + signedQ l q (j + 1)
  by_cases hlow : l ≤ j
  · by_cases heq : l = j
    · subst l
      have hpow : (-1 : K) ^ j = -1 := by
        rw [hj, pow_add, pow_mul]
        norm_num
      simp [signedQ, hpow]
    · have hlt : l < j := by omega
      have hjgt : ¬ j < l := by omega
      have hjne : j ≠ l := by omega
      have hj1gt : ¬ j + 1 < l := by omega
      have hj1ne : j + 1 ≠ l := by omega
      simp [signedQ, hlow, hjgt, hjne, hj1gt, hj1ne]
  · by_cases heq : l = j + 1
    · subst l
      have hpow : (-1 : K) ^ (j + 1) = 1 := by
        rw [hj, show 3 + 2 * k + 1 = 4 + 2 * k by omega, pow_add, pow_mul]
        norm_num
      have hjlt : j < j + 1 := by omega
      simp [signedQ, hlow, hjlt, hpow]
      ring
    · have hgt : j + 1 < l := by omega
      have hjlt : j < l := by omega
      simp [signedQ, hlow, hjlt, hgt]
      ring

theorem sum_pairs (L : List ℕ) (f : ℕ → K) :
    ((L.map fun j => f j + f (j + 1)).sum) =
      (((L.flatMap fun j => [j, j + 1]).map f).sum) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
      simp [List.flatMap_cons, ih, add_assoc]

theorem oddInner_cover (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) :
    (oddInner n).flatMap (fun j => [j, j + 1]) = List.range' 3 (n - 4) := by
  let m := (n - 4) / 2
  have hpar : 2 * m = n - 4 := by
    rcases hn with ⟨k, hk⟩
    dsimp [m]
    omega
  simp only [oddInner, List.flatMap_map]
  have hfun :
      (fun k : ℕ => [3 + 2 * k, 3 + 2 * k + 1]) =
        (fun k : ℕ => [3 + 2 * k, 4 + 2 * k]) := by
    funext k
    have h : 3 + 2 * k + 1 = 4 + 2 * k := by omega
    rw [h]
  change ((List.range m).flatMap fun k => [3 + 2 * k, 3 + 2 * k + 1]) =
    List.range' 3 (n - 4)
  rw [hfun, pair_flatten, hpar]

theorem odd_sign_sum (n l : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (q : ℕ → K) :
    ((oddInner n).map fun j =>
      (if l ≤ j then (1 : K) else -1) * (q j + q (j + 1))).sum =
      ((List.range' 3 (n - 4)).map (signedQ l q)).sum := by
  have hpoint :
      ((oddInner n).map fun j =>
        (if l ≤ j then (1 : K) else -1) * (q j + q (j + 1))) =
      ((oddInner n).map fun j => signedQ l q j + signedQ l q (j + 1)) := by
    apply List.map_congr_left
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    simpa only [show 3 + 2 * k + 1 = 4 + 2 * k by omega] using odd_pair_sign l k q
  rw [hpoint, sum_pairs, oddInner_cover n hn hn4]

theorem hardLabels_cons (n : ℕ) (hn4 : 4 ≤ n) :
    hardLabels n = 2 :: List.range' 3 (n - 4) := by
  unfold hardLabels
  have h : n - 3 = (n - 4) + 1 := by omega
  rw [h, List.range'_succ]

theorem signedQ_total (n l : ℕ) (hn4 : 4 ≤ n)
    (hl : l ∈ hardLabels n) (q : ℕ → K) :
    -q 2 + ((List.range' 3 (n - 4)).map (signedQ l q)).sum +
      (-1 : K) ^ l * q l =
      -((lowerBlock l).map q).sum + ((upperBlock n l).map q).sum := by
  have hl2 : 2 ≤ l := ((mem_hardLabels_iff n l).mp hl).1
  have h2 : signedQ l q 2 = -q 2 := by
    by_cases h : l = 2
    · subst l
      simp [signedQ]
    · have hlt : 2 < l := by omega
      simp [signedQ, hlt]
  have hlow :
      ((lowerBlock l).map (signedQ l q)).sum =
        -((lowerBlock l).map q).sum := by
    calc
      _ = ((lowerBlock l).map fun i => -q i).sum := by
        congr 1
        apply List.map_congr_left
        intro i hi
        have hlt : i < l := by
          have h := (mem_lowerBlock_iff l i).mp hi
          omega
        simp [signedQ, hlt]
      _ = _ := by
        simpa only [List.map_map, Function.comp_def] using
          (List.sum_neg ((lowerBlock l).map q)).symm
  have hup :
      (((upperBlock n l).reverse).map (signedQ l q)).sum =
        ((upperBlock n l).map q).sum := by
    have hpoint :
        ((upperBlock n l).map (signedQ l q)) = (upperBlock n l).map q := by
      apply List.map_congr_left
      intro i hi
      have hgt : l < i := ((mem_upperBlock_iff n l i).mp hi).1
      have hnot : ¬ i < l := by omega
      have hne : i ≠ l := by omega
      simp [signedQ, hnot, hne]
    simpa only [List.map_reverse, List.sum_reverse] using congrArg List.sum hpoint
  have hsplit := canonical_output_word n l hl
  have hglobal :
      ((hardLabels n).map (signedQ l q)).sum =
        ((lowerBlock l).map (signedQ l q)).sum +
        signedQ l q l + (((upperBlock n l).reverse).map (signedQ l q)).sum := by
    rw [← hsplit]
    simp [List.map_append, List.sum_append, add_assoc]
  rw [hardLabels_cons n hn4] at hglobal
  simp only [List.map_cons, List.sum_cons, h2] at hglobal
  rw [hlow, hup] at hglobal
  have hmid : signedQ l q l = -(-1 : K) ^ l * q l := by simp [signedQ]
  rw [hmid] at hglobal
  linear_combination hglobal

theorem canonicalConstant_closed (n l : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hl : l ∈ hardLabels n) (s : ℕ → ℕ → K) :
    canonicalConstant n s l =
      -s 1 n - ((lowerBlock l).map fun i => q n s i).sum +
        ((upperBlock n l).map fun i => q n s i).sum := by
  unfold canonicalConstant
  change -s 1 n - q n s 2 + (-1 : K) ^ l * q n s l +
    ((oddInner n).map fun j =>
      (if l ≤ j then (1 : K) else -1) * (q n s j + q n s (j + 1))).sum =
      -s 1 n - ((lowerBlock l).map fun i => q n s i).sum +
        ((upperBlock n l).map fun i => q n s i).sum
  rw [odd_sign_sum n l hn hn4 (q n s)]
  have htotal := signedQ_total n l hn4 hl (q n s)
  linear_combination htotal

theorem E_on_support_closed (n l : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hl : l ∈ hardLabels n) (s : ℕ → ℕ → K) (σ : List ℕ)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    E n s l (σ ++ [l]) =
      -s 1 n - ((lowerBlock l).map fun i => q n s i).sum +
      ((upperBlock n l).map fun i => q n s i).sum +
      ((upperBlock n l).map fun j => s l j).sum +
      YMEYM.BraidedPhaseDictionary111.inversionExponent s σ
        (lowerBlock l) (upperBlock n l) := by
  rw [E_on_support n l s σ hl hσ, canonicalConstant_closed n l hn hn4 hl s]

theorem invertedCrossPairs_append_singleton {α : Type*} [DecidableEq α]
    (P U : List α) (x : α) (hx : x ∉ U) :
    invertedCrossPairs (P ++ [x]) U = invertedCrossPairs P U := by
  induction P with
  | nil => simp [invertedCrossPairs, hx]
  | cons y P ih =>
      simp only [List.cons_append, invertedCrossPairs]
      rw [List.filter_append]
      simp [hx, ih]

theorem inner_exponent_eq (n l : ℕ) (s : ℕ → ℕ → K)
    (σ : List ℕ) (_hl : l ∈ hardLabels n) :
    ((upperBlock n l).map fun j => s l j).sum +
      YMEYM.BraidedPhaseDictionary111.inversionExponent s σ
        (lowerBlock l) (upperBlock n l).reverse =
      YMEYM.BraidedPhaseDictionary111.inversionExponent s (σ ++ [l])
        (lowerBlock l) (l :: (upperBlock n l).reverse) := by
  have hnot : l ∉ lowerBlock l := by
    intro h
    have hh := (mem_lowerBlock_iff l l).mp h
    omega
  have hanchor :
      (((upperBlock n l).reverse).map fun j => DiskPeriodBG.sp s l j).sum =
        ((upperBlock n l).map fun j => s l j).sum := by
    have hpoint :
        ((upperBlock n l).map fun j => DiskPeriodBG.sp s l j) =
          ((upperBlock n l).map fun j => s l j) := by
      apply List.map_congr_left
      intro j hj
      have hlt : l < j := ((mem_upperBlock_iff n l j).mp hj).1
      simp [DiskPeriodBG.sp, hlt.le]
    simpa only [List.map_reverse, List.sum_reverse] using congrArg List.sum hpoint
  unfold YMEYM.BraidedPhaseDictionary111.inversionExponent
  simp only [internalPairs, List.map_append, List.sum_append,
    invertedCrossPairs_append_singleton σ (lowerBlock l) l hnot]
  simp only [List.map_map, Function.comp_def]
  rw [hanchor]
  ring

private def maskedTable (I : List ℕ) (s : ℕ → ℕ → K) (i j : ℕ) : K :=
  if i ∈ I ∧ j ∈ I then s i j else 0

private theorem masked_sp_eq (I : List ℕ) (s : ℕ → ℕ → K) (i j : ℕ)
    (hi : i ∈ I) (hj : j ∈ I) :
    DiskPeriodBG.sp (maskedTable I s) i j = DiskPeriodBG.sp s i j := by
  unfold DiskPeriodBG.sp maskedTable
  split_ifs <;> simp_all

private theorem masked_sp_zero_left (I : List ℕ) (s : ℕ → ℕ → K) (i j : ℕ)
    (hi : i ∉ I) :
    DiskPeriodBG.sp (maskedTable I s) i j = 0 := by
  unfold DiskPeriodBG.sp maskedTable
  split_ifs <;> simp_all

private theorem internalPairs_mask_prefix (I C H : List ℕ) (s : ℕ → ℕ → K)
    (hC : ∀ x ∈ C, x ∉ I) (hH : ∀ x ∈ H, x ∈ I) :
    (((internalPairs (C ++ H)).map fun p =>
      DiskPeriodBG.sp (maskedTable I s) p.1 p.2).sum : K) =
      ((internalPairs H).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
  induction C with
  | nil =>
      simp only [List.nil_append]
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨a, b⟩ hp
      have hsub := (mem_internalPairs_iff H a b).mp hp
      have ha : a ∈ H := hsub.subset (by simp)
      have hb : b ∈ H := hsub.subset (by simp)
      exact masked_sp_eq I s a b (hH a ha) (hH b hb)
  | cons x xs ih =>
      have hx : x ∉ I := hC x (by simp)
      have hxs : ∀ y ∈ xs, y ∉ I := by
        intro y hy
        exact hC y (by simp [hy])
      simp only [List.cons_append, internalPairs, List.map_append, List.sum_append]
      have hz : ((xs ++ H).map fun y =>
          DiskPeriodBG.sp (maskedTable I s) x y).sum = 0 := by
        have hmap : ((xs ++ H).map fun y =>
            DiskPeriodBG.sp (maskedTable I s) x y) =
            (xs ++ H).map fun _ => (0 : K) := by
          apply List.map_congr_left
          intro y hy
          exact masked_sp_zero_left I s x y hx
        simp [hmap]
      simp only [List.map_map, Function.comp_def] at hz ⊢
      have hz' : ((xs.map fun y => DiskPeriodBG.sp (maskedTable I s) x y).sum +
          (H.map fun y => DiskPeriodBG.sp (maskedTable I s) x y).sum : K) = 0 := by
        simpa only [List.map_append, List.sum_append] using hz
      rw [hz', zero_add]
      exact ih hxs

private theorem invertedCrossPairs_mask_prefix (I Q P U : List ℕ)
    (s : ℕ → ℕ → K) (hQ : ∀ x ∈ Q, x ∉ I) :
    (((invertedCrossPairs (Q ++ P) U).map fun p =>
      DiskPeriodBG.sp (maskedTable I s) p.1 p.2).sum : K) =
      ((invertedCrossPairs P U).map fun p =>
        DiskPeriodBG.sp (maskedTable I s) p.1 p.2).sum := by
  induction Q with
  | nil => simp
  | cons x xs ih =>
      have hx : x ∉ I := hQ x (by simp)
      have hxs : ∀ y ∈ xs, y ∉ I := by
        intro y hy
        exact hQ y (by simp [hy])
      simp only [List.cons_append, invertedCrossPairs, List.map_append, List.sum_append]
      split_ifs
      · simpa using ih hxs
      · have hz : (((((xs ++ P).filter (· ∈ U)).map fun y => (x, y)).map fun p =>
            DiskPeriodBG.sp (maskedTable I s) p.1 p.2).sum : K) = 0 := by
          simp only [List.map_map, Function.comp_def]
          simp [masked_sp_zero_left I s x _ hx]
        rw [hz, zero_add]
        exact ih hxs

private theorem invertedCrossPairs_ignore_left (I B A P : List ℕ)
    (hP : ∀ x ∈ P, x ∈ I) (hB : ∀ x ∈ B, x ∉ I) :
    invertedCrossPairs P (B ++ A) = invertedCrossPairs P A := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
      have hxI : x ∈ I := hP x (by simp)
      have hxB : x ∉ B := by
        intro h
        exact hB x h hxI
      have hxs : ∀ y ∈ xs, y ∈ I := by
        intro y hy
        exact hP y (by simp [hy])
      have hfilter : xs.filter (· ∈ B ++ A) = xs.filter (· ∈ A) := by
        apply List.filter_congr
        intro y hy
        have hyB : y ∉ B := by
          intro h
          exact hB y h (hxs y hy)
        simp [hyB]
      by_cases hxA : x ∈ A
      · have hxBA : x ∈ B ++ A := by simp [hxA]
        simp [invertedCrossPairs, hxA, hxBA, ih hxs]
      · have hxBA : x ∉ B ++ A := by simp [hxB, hxA]
        simp only [invertedCrossPairs, if_neg hxA, if_neg hxBA]
        rw [hfilter, ih hxs]

private theorem invertedCrossPairs_mask_left (I B A P : List ℕ)
    (s : ℕ → ℕ → K) (hP : ∀ x ∈ P, x ∈ I) (hB : ∀ x ∈ B, x ∉ I) :
    (((invertedCrossPairs P (B ++ A)).map fun p =>
      DiskPeriodBG.sp (maskedTable I s) p.1 p.2).sum : K) =
      ((invertedCrossPairs P A).map fun p => DiskPeriodBG.sp s p.1 p.2).sum := by
  rw [invertedCrossPairs_ignore_left I B A P hP hB]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a, b⟩ hp
  obtain ⟨hsub, _, _⟩ := (mem_invertedCrossPairs_iff P A a b).mp hp
  have ha : a ∈ P := hsub.subset (by simp)
  have hb : b ∈ P := hsub.subset (by simp)
  exact masked_sp_eq I s a b (hP a ha) (hP b hb)

/-- The exterior-free interval constant, independent of the distinguished label. -/
def fullIntervalL (n : ℕ) (s : ℕ → ℕ → K) : K :=
  -s 1 n + ((hardLabels n).map fun i => q n s i).sum

theorem fullInterval_phase (n l : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hl : l ∈ hardLabels n) (s : ℕ → ℕ → K) (σ : List ℕ)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    E n s l (σ ++ [l]) =
      fullIntervalL n s -
      2 * ((lowerBlock l).map fun i => q n s i).sum -
      q n s l +
      YMEYM.BraidedPhaseDictionary111.inversionExponent s (σ ++ [l])
        (lowerBlock l) (l :: (upperBlock n l).reverse) := by
  have hsplit :
      ((hardLabels n).map fun i => q n s i).sum =
      ((lowerBlock l).map fun i => q n s i).sum + q n s l +
        ((upperBlock n l).map fun i => q n s i).sum := by
    rw [← canonical_output_word n l hl]
    simp [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
      add_assoc]
  have hre := inversionExponent_reverse_right s σ (lowerBlock l)
    (upperBlock_nodup n l)
  calc
    E n s l (σ ++ [l]) =
        -s 1 n - ((lowerBlock l).map fun i => q n s i).sum +
        ((upperBlock n l).map fun i => q n s i).sum +
        ((upperBlock n l).map fun j => s l j).sum +
        YMEYM.BraidedPhaseDictionary111.inversionExponent s σ
          (lowerBlock l) (upperBlock n l) :=
      E_on_support_closed n l hn hn4 hl s σ hσ
    _ = -s 1 n - ((lowerBlock l).map fun i => q n s i).sum +
        ((upperBlock n l).map fun i => q n s i).sum +
        YMEYM.BraidedPhaseDictionary111.inversionExponent s (σ ++ [l])
          (lowerBlock l) (l :: (upperBlock n l).reverse) := by
      rw [← hre]
      linear_combination (inner_exponent_eq n l s σ hl)
    _ = _ := by
      unfold fullIntervalL
      rw [hsplit]
      ring

theorem invertedCrossPairs_all_left {α : Type*} [DecidableEq α]
    (P U : List α) (h : ∀ x ∈ P, x ∈ U) :
    invertedCrossPairs P U = [] := by
  induction P with
  | nil => rfl
  | cons x P ih =>
      have hx : x ∈ U := h x (by simp)
      have htail : ∀ y ∈ P, y ∈ U := by
        intro y hy
        exact h y (by simp [hy])
      simp [invertedCrossPairs, hx, ih htail]

theorem fullIntervalL_reference (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (s : ℕ → ℕ → K) :
    fullIntervalL n s =
      E n s (n - 2) (hardLabels n) +
      2 * ((lowerBlock (n - 2)).map fun i => q n s i).sum +
      q n s (n - 2) := by
  let v := n - 2
  have hv : v ∈ hardLabels n := by
    rw [mem_hardLabels_iff]
    dsimp [v]
    constructor <;> omega
  have hu : upperBlock n v = [] := by
    simp [upperBlock, v]
  have hσ : lowerBlock v ∈ shuffles (lowerBlock v) (upperBlock n v) := by
    rw [hu]
    simp
  have hword : lowerBlock v ++ [v] = hardLabels n := by
    have h := canonical_output_word n v hv
    rw [hu] at h
    simpa using h
  have hnot : v ∉ lowerBlock v := by
    intro h
    have hh := (mem_lowerBlock_iff v v).mp h
    omega
  have hinv :
      YMEYM.BraidedPhaseDictionary111.inversionExponent s
        (lowerBlock v ++ [v]) (lowerBlock v) [v] = 0 := by
    unfold YMEYM.BraidedPhaseDictionary111.inversionExponent
    rw [invertedCrossPairs_append_singleton (lowerBlock v) (lowerBlock v) v hnot]
    have hself : invertedCrossPairs (lowerBlock v) (lowerBlock v) = [] :=
      invertedCrossPairs_all_left _ _ (fun x hx => hx)
    rw [hself]
    simp [internalPairs]
  have hphase := fullInterval_phase n v hn hn4 hv s (lowerBlock v) hσ
  rw [hword, hu] at hphase
  rw [hword] at hinv
  simp only [List.reverse_nil] at hphase
  rw [hinv] at hphase
  linear_combination -hphase

theorem pos_prefix (β X : List ℕ) {i : ℕ} (hi : i ∈ β) :
    pos (β ++ X) i = pos β i := by
  unfold pos
  rw [List.idxOf_append_of_mem hi]

theorem pos_suffix (β X : List ℕ) {i : ℕ} (hi : i ∉ β) :
    pos (β ++ X) i = β.length + pos X i := by
  unfold pos
  rw [List.idxOf_append]
  simp only [if_neg hi]
  omega

theorem pos_prefix_lt_suffix (β X : List ℕ) {i j : ℕ}
    (hi : i ∈ β) (hj : j ∉ β) :
    pos (β ++ X) i < pos (β ++ X) j := by
  rw [pos_prefix β X hi, pos_suffix β X hj]
  have hidx := List.idxOf_lt_length_iff.mpr hi
  unfold pos
  omega

theorem pos_suffix_order (β X : List ℕ) {i j : ℕ}
    (hi : i ∉ β) (hj : j ∉ β) :
    pos (β ++ X) j < pos (β ++ X) i ↔ pos X j < pos X i := by
  rw [pos_suffix β X hi, pos_suffix β X hj]
  omega

theorem theta_prefix_suffix_change
    (β τ I : List ℕ) (i j : ℕ) (hij : i < j)
    (hi : i ∈ β ∨ i ∈ I) (hj : j ∈ β ∨ j ∈ I)
    (hdis : ∀ x ∈ I, x ∉ β)
    (hI : I.Pairwise (· < ·)) (hInodup : I.Nodup) :
    theta ((pos (β ++ τ) i : ℤ) - (pos (β ++ τ) j : ℤ)) =
      theta ((pos (β ++ I) i : ℤ) - (pos (β ++ I) j : ℤ)) +
      if i ∈ I ∧ j ∈ I then
        theta ((pos τ i : ℤ) - (pos τ j : ℤ))
      else 0 := by
  rw [theta_natSub, theta_natSub, theta_natSub]
  by_cases hii : i ∈ I
  · have hni := hdis i hii
    by_cases hjj : j ∈ I
    · have hnj := hdis j hjj
      have hsub : [i, j].Sublist I :=
        pair_sublist_of_pairwise hI hii hjj (Nat.ne_of_lt hij) (Nat.lt_asymm hij)
      have hidx := idxOf_lt_of_pair_sublist hInodup (Nat.ne_of_lt hij) hsub
      have hbase : ¬ pos (β ++ I) j < pos (β ++ I) i := by
        rw [pos_suffix_order β I hni hnj]
        unfold pos
        omega
      have hpos := pos_suffix_order β τ hni hnj
      by_cases hlocal : pos τ j < pos τ i
      · have hfull : pos (β ++ τ) j < pos (β ++ τ) i := hpos.mpr hlocal
        simp [hii, hjj, hbase, hlocal, hfull]
      · have hfull : ¬ pos (β ++ τ) j < pos (β ++ τ) i :=
          fun h => hlocal (hpos.mp h)
        simp [hii, hjj, hbase, hlocal, hfull]
    · have hjβ : j ∈ β := hj.resolve_right hjj
      have hτ : pos (β ++ τ) j < pos (β ++ τ) i :=
        pos_prefix_lt_suffix β τ hjβ hni
      have hIpos : pos (β ++ I) j < pos (β ++ I) i :=
        pos_prefix_lt_suffix β I hjβ hni
      simp [hii, hjj, hτ, hIpos]
  · have hiβ : i ∈ β := hi.resolve_right hii
    by_cases hjj : j ∈ I
    · have hnj := hdis j hjj
      have hτ : ¬ pos (β ++ τ) j < pos (β ++ τ) i := by
        have h := pos_prefix_lt_suffix β τ hiβ hnj
        omega
      have hIpos : ¬ pos (β ++ I) j < pos (β ++ I) i := by
        have h := pos_prefix_lt_suffix β I hiβ hnj
        omega
      simp [hii, hjj, hτ, hIpos]
    · have hjβ : j ∈ β := hj.resolve_right hjj
      rw [pos_prefix β τ hiβ, pos_prefix β τ hjβ,
        pos_prefix β I hiβ, pos_prefix β I hjβ]
      simp [hii]

theorem mem_interval_iff (u v x : ℕ) (huv : u ≤ v) :
    x ∈ interval u v ↔ u ≤ x ∧ x ≤ v := by
  rw [interval, List.mem_range'_1]
  constructor <;> omega

theorem mem_outerLow_iff (u x : ℕ) (hu : 2 ≤ u) :
    x ∈ outerLow u ↔ 2 ≤ x ∧ x < u := by
  rw [outerLow, List.mem_range'_1]
  constructor <;> omega

theorem mem_outerHigh_iff (n v x : ℕ) (hvn : v ≤ n - 2) :
    x ∈ outerHigh n v ↔ v < x ∧ x ≤ n - 2 := by
  rw [outerHigh, List.mem_reverse, List.mem_range'_1]
  constructor <;> omega

theorem exterior_interval_partition (n u v : ℕ)
    (hn4 : 4 ≤ n) (hu : 2 ≤ u) (huv : u ≤ v) (hvn : v ≤ n - 2)
    (β : List ℕ) (hβ : β ∈ shuffles (outerLow u) (outerHigh n v)) :
    (∀ x ∈ hardLabels n, x ∈ β ∨ x ∈ interval u v) ∧
      (∀ x ∈ interval u v, x ∉ β) := by
  have hβmem (x : ℕ) :
      x ∈ β ↔ x ∈ outerLow u ∨ x ∈ outerHigh n v := by
    rw [(perm_of_mem_shuffles _ _ _ hβ).mem_iff, List.mem_append]
  constructor
  · intro x hx
    have hh := (mem_hardLabels_iff n x).mp hx
    have hx2 : 2 ≤ x := hh.1
    have hxn : x ≤ n - 2 := by omega
    by_cases hxu : x < u
    · exact Or.inl ((hβmem x).mpr (Or.inl ((mem_outerLow_iff u x hu).mpr ⟨hx2, hxu⟩)))
    · by_cases hxv : v < x
      · exact Or.inl ((hβmem x).mpr (Or.inr
          ((mem_outerHigh_iff n v x hvn).mpr ⟨hxv, hxn⟩)))
      · exact Or.inr ((mem_interval_iff u v x huv).mpr ⟨by omega, by omega⟩)
  · intro x hxI hxβ
    have hbound := (mem_interval_iff u v x huv).mp hxI
    rcases (hβmem x).mp hxβ with hxlo | hxhi
    · have h := (mem_outerLow_iff u x hu).mp hxlo
      omega
    · have h := (mem_outerHigh_iff n v x hvn).mp hxhi
      omega

def thetaSum (n : ℕ) (s : ℕ → ℕ → K) (w : List ℕ) : K :=
  ((hardPairs n).map fun p =>
    (theta ((pos w p.1 : ℤ) - (pos w p.2 : ℤ)) : K) * s p.1 p.2).sum

def intervalInversion (n u v : ℕ) (s : ℕ → ℕ → K) (τ : List ℕ) : K :=
  ((hardPairs n).map fun p =>
    if p.1 ∈ interval u v ∧ p.2 ∈ interval u v then
      (theta ((pos τ p.1 : ℤ) - (pos τ p.2 : ℤ)) : K) * s p.1 p.2
    else 0).sum

private theorem thetaSum_masked_eq_interval (n u v : ℕ) (s : ℕ → ℕ → K)
    (β τ : List ℕ) (hdis : ∀ x ∈ interval u v, x ∉ β) :
    thetaSum n (maskedTable (interval u v) s) (β ++ τ) =
      intervalInversion n u v s τ := by
  unfold thetaSum intervalInversion
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i, j⟩ hp
  by_cases hi : i ∈ interval u v
  · by_cases hj : j ∈ interval u v
    · have hni := hdis i hi
      have hnj := hdis j hj
      have hθ : theta ((pos (β ++ τ) i : ℤ) - (pos (β ++ τ) j : ℤ)) =
          theta ((pos τ i : ℤ) - (pos τ j : ℤ)) := by
        simp only [theta_natSub]
        simp only [pos_suffix_order β τ hni hnj]
      simp [maskedTable, hi, hj, hθ]
    · simp [maskedTable, hi, hj]
  · simp [maskedTable, hi]

theorem thetaSum_prefix_suffix_change (n u v : ℕ)
    (hn4 : 4 ≤ n) (hu : 2 ≤ u) (huv : u ≤ v) (hvn : v ≤ n - 2)
    (s : ℕ → ℕ → K) (β τ : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v)) :
    thetaSum n s (β ++ τ) =
      thetaSum n s (β ++ interval u v) + intervalInversion n u v s τ := by
  have hpart := exterior_interval_partition n u v hn4 hu huv hvn β hβ
  have hI : (interval u v).Pairwise (· < ·) := by
    unfold interval
    exact List.pairwise_lt_range'
  have hInodup : (interval u v).Nodup := by
    unfold interval
    exact List.nodup_range'
  unfold thetaSum intervalInversion
  have hmap :
      ((hardPairs n).map fun p =>
        (theta ((pos (β ++ τ) p.1 : ℤ) - (pos (β ++ τ) p.2 : ℤ)) : K) * s p.1 p.2) =
      ((hardPairs n).map fun p =>
        (theta ((pos (β ++ interval u v) p.1 : ℤ) -
          (pos (β ++ interval u v) p.2 : ℤ)) : K) * s p.1 p.2 +
        (if p.1 ∈ interval u v ∧ p.2 ∈ interval u v then
          (theta ((pos τ p.1 : ℤ) - (pos τ p.2 : ℤ)) : K) * s p.1 p.2
        else 0)) := by
    apply List.map_congr_left
    intro p hp
    obtain ⟨hi, hj, hij⟩ := (mem_hardPairs_iff n p).mp hp
    have hθ := theta_prefix_suffix_change β τ (interval u v) p.1 p.2 hij
      (hpart.1 p.1 hi) (hpart.1 p.2 hj) hpart.2 hI hInodup
    by_cases hboth : p.1 ∈ interval u v ∧ p.2 ∈ interval u v
    · simp only [if_pos hboth] at hθ ⊢
      rw [hθ]
      push_cast
      ring
    · simp only [if_neg hboth] at hθ ⊢
      rw [hθ]
      simp
  rw [hmap, List.sum_map_add]

theorem E_on_support_theta_full (n l : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hl : l ∈ hardLabels n) (s : ℕ → ℕ → K) (σ : List ℕ)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    E n s l (σ ++ [l]) =
      fullIntervalL n s -
      2 * ((lowerBlock l).map fun i => q n s i).sum -
      q n s l + thetaSum n s (σ ++ [l]) := by
  have hE := E_on_support n l s σ hl hσ
  have hθ := theta_sum_eq_inversionExponent n l s σ hl hσ
  change thetaSum n s (σ ++ [l]) =
      ((upperBlock n l).map fun j => s l j).sum +
      YMEYM.BraidedPhaseDictionary111.inversionExponent s σ
        (lowerBlock l) (upperBlock n l) at hθ
  rw [canonicalConstant_closed n l hn hn4 hl s] at hE
  have hsplit :
      ((hardLabels n).map fun i => q n s i).sum =
        ((lowerBlock l).map fun i => q n s i).sum + q n s l +
        ((upperBlock n l).map fun i => q n s i).sum := by
    rw [← canonical_output_word n l hl]
    simp [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
      add_assoc]
  unfold fullIntervalL
  rw [hsplit]
  linear_combination hE - hθ

theorem concatenated_shuffle (n u l v : ℕ) (hu : 2 ≤ u) (hul : u ≤ l)
    (hlv : l ≤ v) (hvn : v ≤ n - 2) (β P : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (hP : P ∈ shuffles (innerLow u l) (innerHigh l v)) :
    β ++ P ∈ shuffles (lowerBlock l) (upperBlock n l) := by
  rw [lower_split u l hu hul, upper_split n l v hlv hvn]
  exact mem_shuffles_of_shuffle
    (shuffle_append (shuffle_of_mem _ _ _ hβ) (shuffle_of_mem _ _ _ hP))

def intervalL (n u v : ℕ) (s : ℕ → ℕ → K) (β : List ℕ) : K :=
  E n s v (β ++ interval u v) +
    2 * ((innerLow u v).map fun i => q n s i).sum + q n s v

/-- Exact off-cut phase decomposition for any supported interval suffix, with a literal
    reference value of the 029 exponent at its right endpoint. -/
theorem interval_phase (n u l v : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (hul : u ≤ l) (hlv : l ≤ v) (hvn : v ≤ n - 2)
    (s : ℕ → ℕ → K) (β P : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (hP : P ∈ shuffles (innerLow u l) (innerHigh l v)) :
    E n s l (β ++ P ++ [l]) =
      intervalL n u v s β +
      intervalInversion n u v s (P ++ [l]) -
      2 * ((innerLow u l).map fun i => q n s i).sum -
      q n s l := by
  have hl : l ∈ hardLabels n := by
    rw [mem_hardLabels_iff]
    constructor <;> omega
  have hv : v ∈ hardLabels n := by
    rw [mem_hardLabels_iff]
    constructor <;> omega
  have hσ := concatenated_shuffle n u l v hu hul hlv hvn β P hβ hP
  have hInnerV : innerHigh v v = [] := by simp [innerHigh]
  have hPref : innerLow u v ∈ shuffles (innerLow u v) (innerHigh v v) := by
    rw [hInnerV]
    simp
  have hσref := concatenated_shuffle n u v v hu (by omega) le_rfl hvn
    β (innerLow u v) hβ hPref
  have hI : interval u v = innerLow u v ++ [v] := by
    simpa [innerHigh, List.append_assoc] using interval_split u v v (by omega) le_rfl
  have hword : (β ++ innerLow u v) ++ [v] = β ++ interval u v := by
    rw [hI]
    simp only [List.append_assoc]
  have hLowL :
      ((lowerBlock l).map fun i => q n s i).sum =
        ((outerLow u).map fun i => q n s i).sum +
        ((innerLow u l).map fun i => q n s i).sum := by
    rw [lower_split u l hu hul]
    simp [List.map_append, List.sum_append]
  have hLowV :
      ((lowerBlock v).map fun i => q n s i).sum =
        ((outerLow u).map fun i => q n s i).sum +
        ((innerLow u v).map fun i => q n s i).sum := by
    rw [lower_split u v hu (by omega)]
    simp [List.map_append, List.sum_append]
  have hθ := thetaSum_prefix_suffix_change n u v hn4 hu (by omega) hvn
    s β (P ++ [l]) hβ
  have hE := E_on_support_theta_full n l hn hn4 hl s (β ++ P) hσ
  have hEref := E_on_support_theta_full n v hn hn4 hv s
    (β ++ innerLow u v) hσref
  rw [hword, hLowV] at hEref
  rw [hLowL] at hE
  simp only [List.append_assoc] at hE ⊢
  rw [hθ] at hE
  unfold intervalL
  linear_combination hE - hEref

theorem full_intervalInversion_eq_111 (n l : ℕ) (_hn4 : 4 ≤ n)
    (hl : l ∈ hardLabels n) (s : ℕ → ℕ → K) (σ : List ℕ)
    (hσ : σ ∈ shuffles (lowerBlock l) (upperBlock n l)) :
    intervalInversion n 2 (n - 2) s (σ ++ [l]) =
      YMEYM.BraidedPhaseDictionary111.inversionExponent s (σ ++ [l])
        (lowerBlock l) (l :: (upperBlock n l).reverse) := by
  have hI : interval 2 (n - 2) = hardLabels n := by
    unfold interval hardLabels
    congr 1
  have hval :
      intervalInversion n 2 (n - 2) s (σ ++ [l]) =
        thetaSum n s (σ ++ [l]) := by
    unfold intervalInversion thetaSum
    rw [hI]
    congr 1
    apply List.map_congr_left
    intro p hp
    obtain ⟨hi, hj, _⟩ := (mem_hardPairs_iff n p).mp hp
    simp [hi, hj]
  have hθ := theta_sum_eq_inversionExponent n l s σ hl hσ
  change thetaSum n s (σ ++ [l]) =
      ((upperBlock n l).map fun j => s l j).sum +
      YMEYM.BraidedPhaseDictionary111.inversionExponent s σ
        (lowerBlock l) (upperBlock n l) at hθ
  have hre := inversionExponent_reverse_right s σ (lowerBlock l)
    (upperBlock_nodup n l)
  rw [hval, hθ, ← hre]
  exact inner_exponent_eq n l s σ hl

theorem inner_exponent_eq_interval (u l v : ℕ) (hul : u ≤ l) (hlv : l ≤ v)
    (s : ℕ → ℕ → K) (P : List ℕ) :
    ((innerHigh l v).map fun j => s l j).sum +
      YMEYM.BraidedPhaseDictionary111.inversionExponent s P
        (innerLow u l) (innerHigh l v).reverse =
      YMEYM.BraidedPhaseDictionary111.inversionExponent s (P ++ [l])
        (innerLow u l) (l :: (innerHigh l v).reverse) := by
  have hnot : l ∉ innerLow u l := by
    simp [innerLow, List.mem_range'_1]
    omega
  have hanchor :
      (((innerHigh l v).reverse).map fun j => DiskPeriodBG.sp s l j).sum =
        ((innerHigh l v).map fun j => s l j).sum := by
    have hpoint :
        ((innerHigh l v).map fun j => DiskPeriodBG.sp s l j) =
          ((innerHigh l v).map fun j => s l j) := by
      apply List.map_congr_left
      intro j hj
      have hlt : l < j := by
        simp only [innerHigh, List.mem_reverse, List.mem_range'_1] at hj
        omega
      simp [DiskPeriodBG.sp, hlt.le]
    simpa only [List.map_reverse, List.sum_reverse] using congrArg List.sum hpoint
  unfold YMEYM.BraidedPhaseDictionary111.inversionExponent
  simp only [internalPairs, List.map_append, List.sum_append,
    invertedCrossPairs_append_singleton P (innerLow u l) l hnot]
  simp only [List.map_map, Function.comp_def]
  rw [hanchor]
  ring

/-- On an arbitrary consecutive hard-label interval, the position-based inversion is exactly
the 111 inversion exponent of the inner shuffle, including the distinguished final label. -/
theorem intervalInversion_eq_111 (n u l v : ℕ) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (hul : u ≤ l) (hlv : l ≤ v) (hvn : v ≤ n - 2)
    (s : ℕ → ℕ → K) (β P : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (hP : P ∈ shuffles (innerLow u l) (innerHigh l v)) :
    intervalInversion n u v s (P ++ [l]) =
      YMEYM.BraidedPhaseDictionary111.inversionExponent s (P ++ [l])
        (innerLow u l) (l :: (innerHigh l v).reverse) := by
  let I := interval u v
  let B := outerLow u
  let A := innerLow u l
  let C := outerHigh n v
  let H := innerHigh l v
  have hI (x : ℕ) : x ∈ I ↔ u ≤ x ∧ x ≤ v :=
    mem_interval_iff u v x (by omega)
  have hB : ∀ x ∈ B, x ∉ I := by
    intro x hxB hxI
    have hb := (mem_outerLow_iff u x hu).mp hxB
    have hi := (hI x).mp hxI
    omega
  have hC : ∀ x ∈ C, x ∉ I := by
    intro x hxC hxI
    have hc := (mem_outerHigh_iff n v x hvn).mp hxC
    have hi := (hI x).mp hxI
    omega
  have hA : ∀ x ∈ A, x ∈ I := by
    intro x hxA
    apply (hI x).mpr
    simp only [A, innerLow, List.mem_range'_1] at hxA
    omega
  have hH : ∀ x ∈ H, x ∈ I := by
    intro x hxH
    apply (hI x).mpr
    simp only [H, innerHigh, List.mem_reverse, List.mem_range'_1] at hxH
    omega
  have hlI : l ∈ I := (hI l).mpr ⟨hul, hlv⟩
  have hβdis : ∀ x ∈ I, x ∉ β :=
    (exterior_interval_partition n u v hn4 hu (by omega) hvn β hβ).2
  have hβoutside : ∀ x ∈ β, x ∉ I := by
    intro x hx
    have hx' : x ∈ B ∨ x ∈ C := by
      exact List.mem_append.mp ((perm_of_mem_shuffles _ _ _ hβ).mem_iff.mp hx)
    rcases hx' with hb | hc
    · exact hB x hb
    · exact hC x hc
  have hPmem (x : ℕ) : x ∈ P ↔ x ∈ A ∨ x ∈ H := by
    rw [(perm_of_mem_shuffles _ _ _ hP).mem_iff, List.mem_append]
  have hPinside : ∀ x ∈ P, x ∈ I := by
    intro x hx
    rcases (hPmem x).mp hx with hxA | hxH
    · exact hA x hxA
    · exact hH x hxH
  have hlow : lowerBlock l = B ++ A := lower_split u l hu hul
  have hhigh : upperBlock n l = C ++ H := upper_split n l v hlv hvn
  have hlHard : l ∈ hardLabels n :=
    (mem_hardLabels_iff n l).mpr ⟨by omega, by omega⟩
  have hσ := concatenated_shuffle n u l v hu hul hlv hvn β P hβ hP
  let sm := maskedTable I s
  have hθ := theta_sum_eq_inversionExponent n l sm (β ++ P) hlHard hσ
  change thetaSum n sm ((β ++ P) ++ [l]) =
      ((upperBlock n l).map fun j => sm l j).sum +
      YMEYM.BraidedPhaseDictionary111.inversionExponent sm (β ++ P)
        (lowerBlock l) (upperBlock n l) at hθ
  have hleft : thetaSum n sm ((β ++ P) ++ [l]) =
      intervalInversion n u v s (P ++ [l]) := by
    simpa only [List.append_assoc] using
      (thetaSum_masked_eq_interval n u v s β (P ++ [l]) hβdis)
  have hanchor : ((upperBlock n l).map fun j => sm l j).sum =
      (H.map fun j => s l j).sum := by
    rw [hhigh, List.map_append, List.sum_append]
    have hzero : ((C.map fun j => sm l j).sum : K) = 0 := by
      have hmap : (C.map fun j => sm l j) = C.map fun _ => (0 : K) := by
        apply List.map_congr_left
        intro j hj
        simp [sm, maskedTable, hC j hj]
      simp [hmap]
    have hsame : (H.map fun j => sm l j) = H.map fun j => s l j := by
      apply List.map_congr_left
      intro j hj
      simp [sm, maskedTable, hlI, hH j hj]
    rw [hzero, hsame, zero_add]
  have hexp :
      YMEYM.BraidedPhaseDictionary111.inversionExponent sm (β ++ P)
        (lowerBlock l) (upperBlock n l) =
      YMEYM.BraidedPhaseDictionary111.inversionExponent s P A H := by
    unfold YMEYM.BraidedPhaseDictionary111.inversionExponent
    rw [hlow, hhigh]
    rw [internalPairs_mask_prefix I C H s hC hH]
    rw [invertedCrossPairs_mask_prefix I β P (B ++ A) s hβoutside]
    rw [invertedCrossPairs_mask_left I B A P s hPinside hB]
  rw [hleft, hanchor, hexp] at hθ
  have hHnodup : H.Nodup := by
    unfold H innerHigh
    exact List.nodup_reverse.mpr List.nodup_range'
  have hre := inversionExponent_reverse_right s P A hHnodup
  rw [← hre] at hθ
  exact hθ.trans (inner_exponent_eq_interval u l v hul hlv s P)

/-- The arbitrary-interval 029 phase in the literal 111 exponent convention. -/
theorem interval_phase_111 (n u l v : ℕ) (hn : Even n) (hn4 : 4 ≤ n)
    (hu : 2 ≤ u) (hul : u ≤ l) (hlv : l ≤ v) (hvn : v ≤ n - 2)
    (s : ℕ → ℕ → K) (β P : List ℕ)
    (hβ : β ∈ shuffles (outerLow u) (outerHigh n v))
    (hP : P ∈ shuffles (innerLow u l) (innerHigh l v)) :
    E n s l (β ++ P ++ [l]) =
      intervalL n u v s β -
      2 * ((innerLow u l).map fun i => q n s i).sum -
      q n s l +
      YMEYM.BraidedPhaseDictionary111.inversionExponent s (P ++ [l])
        (innerLow u l) (l :: (innerHigh l v).reverse) := by
  have h := interval_phase n u l v hn hn4 hu hul hlv hvn s β P hβ hP
  rw [intervalInversion_eq_111 n u l v hn4 hu hul hlv hvn s β P hβ hP] at h
  linear_combination h

end Phase

end YMEYM.CanonicalIntervalPhase133
