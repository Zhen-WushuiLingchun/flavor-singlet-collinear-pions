import YMEYM.CyclicK4Rooted

/-! The four consecutive odd-length `K` words behind the flattened quartic
coefficient. The primitive blocks are the actual Cayley-current blocks. -/
set_option autoImplicit false
namespace YMEYM.CyclicK4Direct

noncomputable section
open CayleyTrees ChiralAction SourceCyclicTrees CyclicK4Rooted
open scoped Fin.NatCast Fin.CommRing

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (P : V)

/-- One term in `K=(Dπ)(1+π²)⁻¹`, with the first primitive block
differentiated and an even number of following blocks. -/
def KwordTerm (p : List (List V)) : K :=
  (-1 : K) ^ ((p.length - 1) / 2) *
    tBlock B P (p.headD []) * currentProd B p

/-- The finite coefficient of `K=(Dπ)(1+π²)⁻¹`: an odd number of positive
odd primitive-current blocks, with the first block differentiated. -/
def Kcoeff (w : List V) : K :=
  ((splits w).filter fun p => p.length % 2 = 1 && p.all fun b => b.length % 2 = 1).map
    (KwordTerm B P) |>.sum

/-- The consecutive primitive blocks in a K word starting at `o`. -/
def segment (p : List (List V)) (o l : ℕ) : List (List V) :=
  (p.drop o).take l

def gap1 (k : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 * k.1 + 1
def gap2 (k : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 * k.2.1 + 1
def gap3 (k : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 * k.2.2.1 + 1
def gap4 (k : ℕ × ℕ × ℕ × ℕ) : ℕ := 2 * k.2.2.2 + 1

theorem gaps_sum (r : ℕ) (k : ℕ × ℕ × ℕ × ℕ) (hk : k ∈ Kset r) :
    gap1 k + gap2 k + gap3 k + gap4 k = r := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  rcases (mem_Kset_iff r k1 k2 k3 k4).mp hk with ⟨_, _, _, _, hs⟩
  simp only [gap1, gap2, gap3, gap4]
  omega

theorem segment_concat (p : List (List V)) (a b c d : ℕ)
    (h : a + b + c + d = p.length) :
    segment p 0 a ++ segment p a b ++ segment p (a + b) c ++
      segment p (a + b + c) d = p := by
  have ht : (p.drop (a + b + c)).take d = p.drop (a + b + c) := by
    apply (List.take_eq_self_iff _).mpr
    simp only [List.length_drop]
    omega
  simp only [segment, List.drop_zero, ht, List.append_assoc]
  rw [List.drop_take_append_drop p (a + b) c]
  rw [List.drop_take_append_drop p a b]
  exact List.take_append_drop a p

theorem currentProd_segments (p : List (List V)) (a b c d : ℕ)
    (h : a + b + c + d = p.length) :
    currentProd B (segment p 0 a) * currentProd B (segment p a b) *
      currentProd B (segment p (a + b) c) *
        currentProd B (segment p (a + b + c) d) = currentProd B p := by
  have hc := segment_concat p a b c d h
  conv_rhs => rw [← hc]
  simp only [currentProd, List.map_append, List.prod_append]

/-- A single `K` factor of `2k+1` consecutive primitive blocks. -/
def Ksegment (p : List (List V)) [NeZero p.length]
    (mark : Fin p.length) (o k : ℕ) : K :=
  (-1 : K) ^ k * tAt B P p.length p mark *
    currentProd B (segment p o (2 * k + 1))

/-- A whole odd primitive partition is precisely the corresponding single
`Kcoeff` summand; the distinguished mark is its first block. -/
theorem Ksegment_whole_eq_KwordTerm (p : List (List V)) [NeZero p.length]
    (k : ℕ) (hk : p.length = 2 * k + 1) :
    Ksegment B P p (0 : Fin p.length) 0 k = KwordTerm B P p := by
  have htake : p.take (2 * k + 1) = p := by rw [← hk]; exact List.take_length
  have hexp : (p.length - 1) / 2 = k := by omega
  cases p with
  | nil => simp at hk
  | cons b bs =>
      simp only [Ksegment, KwordTerm, segment, List.drop_zero, htake, hexp, tAt]
      simp

/-- Four nonempty consecutive K words, indexed by their odd primitive-block
lengths `2kᵢ+1`. `Kset` requires their total length to be `p.length`. -/
def fourKSegments (p : List (List V)) [NeZero p.length] : K :=
  ∑ k ∈ Kset p.length,
    let m := marks p.length k 0
    Ksegment B P p m.1 0 k.1 *
    Ksegment B P p m.2.1 (gap1 k) k.2.1 *
    Ksegment B P p m.2.2.1 (gap1 k + gap2 k) k.2.2.1 *
    Ksegment B P p m.2.2.2 (gap1 k + gap2 k + gap3 k) k.2.2.2

def fourKSegmentsSafe (p : List (List V)) : K :=
  if h : p.length = 0 then 0 else
    letI : NeZero p.length := ⟨h⟩
    fourKSegments B P p

theorem fourKSegments_eq_rootedTerm (p : List (List V)) [NeZero p.length] :
    fourKSegments B P p = rootedTerm B P p.length p := by
  classical
  have hterm (k : ℕ × ℕ × ℕ × ℕ) (hk : k ∈ Kset p.length) :
      (let m := marks p.length k 0
       Ksegment B P p m.1 0 k.1 *
       Ksegment B P p m.2.1 (gap1 k) k.2.1 *
       Ksegment B P p m.2.2.1 (gap1 k + gap2 k) k.2.2.1 *
       Ksegment B P p m.2.2.2 (gap1 k + gap2 k + gap3 k) k.2.2.2) =
        (-1 : K) ^ (p.length / 2 - 2) *
          quad (tAt B P p.length p) (marks p.length k 0) * currentProd B p := by
    have hsum := gaps_sum p.length k hk
    have hpow :
        (-1 : K) ^ k.1 * (-1 : K) ^ k.2.1 *
          (-1 : K) ^ k.2.2.1 * (-1 : K) ^ k.2.2.2 =
            (-1 : K) ^ (p.length / 2 - 2) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      simp only [gap1, gap2, gap3, gap4] at hsum
      omega
    have hprod := currentProd_segments B p (gap1 k) (gap2 k) (gap3 k) (gap4 k) hsum
    dsimp only
    simp only [Ksegment, quad]
    calc
      _ =
          ((-1 : K) ^ k.1 * (-1 : K) ^ k.2.1 *
            (-1 : K) ^ k.2.2.1 * (-1 : K) ^ k.2.2.2) *
          (tAt B P p.length p (marks p.length k 0).1 *
            tAt B P p.length p (marks p.length k 0).2.1 *
            tAt B P p.length p (marks p.length k 0).2.2.1 *
            tAt B P p.length p (marks p.length k 0).2.2.2) *
          (currentProd B (segment p 0 (gap1 k)) *
            currentProd B (segment p (gap1 k) (gap2 k)) *
            currentProd B (segment p (gap1 k + gap2 k) (gap3 k)) *
            currentProd B (segment p (gap1 k + gap2 k + gap3 k) (gap4 k))) := by
            simp only [gap1, gap2, gap3, gap4]
            ring
      _ = _ := by rw [hpow, hprod]
  calc
    fourKSegments B P p =
        ∑ k ∈ Kset p.length,
          (-1 : K) ^ (p.length / 2 - 2) *
            quad (tAt B P p.length p) (marks p.length k 0) * currentProd B p := by
      unfold fourKSegments
      exact Finset.sum_congr rfl hterm
    _ = rootedTerm B P p.length p := by
      unfold rootedTerm
      rw [Finset.mul_sum, Finset.sum_mul]

/-- The actual four-K-word coefficient, with positional cyclic starts and
primitive-current partitions left explicit. -/
def cyclicK4 (w : List V) : K :=
  ((List.range w.length).map fun j =>
    ((srcSplits (w.rotate j)).map fun (p : List (List V)) =>
      fourKSegmentsSafe B P p).sum).sum

theorem fourKSegmentsSafe_eq_rootedTermSafe (p : List (List V)) :
    fourKSegmentsSafe B P p = rootedTermSafe B P p := by
  by_cases h : p.length = 0
  · simp [fourKSegmentsSafe, rootedTermSafe, h]
  · letI : NeZero p.length := ⟨h⟩
    simp only [fourKSegmentsSafe, rootedTermSafe, dif_neg h]
    exact fourKSegments_eq_rootedTerm B P p

theorem cyclicK4_eq_expanded (w : List V) :
    cyclicK4 B P w = cyclicK4Expanded B P w := by
  classical
  calc
    cyclicK4 B P w =
        ∑ x ∈ presSet w, fourKSegmentsSafe B P x.2 := by
      unfold cyclicK4 presSet
      rw [Finset.sum_sigma, ← List.toFinset_range,
        List.sum_toFinset _ List.nodup_range]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [List.sum_toFinset _ (nodup_srcSplits _)]
    _ = ∑ x ∈ presSet w, rootedTermSafe B P x.2 := by
      apply Finset.sum_congr rfl
      intro x _
      exact fourKSegmentsSafe_eq_rootedTermSafe B P x.2
    _ = cyclicK4Expanded B P w := rfl

/-- Exact all-length trace/source coefficient, now with the quartic expression
as four consecutive finite K words rather than the flattened marked sum. -/
theorem cyclicK4_eq_48_treeSum (w : List V) :
    cyclicK4 B P w = 48 * treeSum B P w := by
  rw [cyclicK4_eq_expanded, cyclicK4Expanded_eq_48_treeSum]

/-- The normalization in the paper's tree/source direction. -/
theorem treeSum_eq_cyclicK4_div_48 (w : List V) :
    treeSum B P w = cyclicK4 B P w / 48 := by
  rw [cyclicK4_eq_48_treeSum]
  have h48 : (48 : K) ≠ 0 := by norm_num
  field_simp

end
end YMEYM.CyclicK4Direct
