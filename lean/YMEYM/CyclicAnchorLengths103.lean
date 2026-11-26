import YMEYM.CyclicTripleLengths103

/-! The anchor-last four marks are uniquely encoded by five nonnegative
lengths: the prefix, three positive central blocks, and the suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace YMEYM.CyclicGradient103

noncomputable section
open ChiralAction
open scoped Fin.NatCast Fin.CommRing

abbrev AnchorLengths := ℕ × ℕ × ℕ × ℕ × ℕ

def anchorLengths (n : ℕ) : Finset AnchorLengths :=
  let s := Finset.range (n+1)
  (s ×ˢ (s ×ˢ (s ×ˢ (s ×ˢ s)))).filter fun k =>
    0 < k.2.1 ∧ 0 < k.2.2.1 ∧ 0 < k.2.2.2.1 ∧
      k.1 + k.2.1 + k.2.2.1 + k.2.2.2.1 + k.2.2.2.2 + 1 = n

theorem mem_anchorLengths_iff (n p b c d q : ℕ) :
    (p,b,c,d,q) ∈ anchorLengths n ↔
      0 < b ∧ 0 < c ∧ 0 < d ∧ p+b+c+d+q+1=n := by
  simp only [anchorLengths,Finset.mem_filter,Finset.mem_product,
    Finset.mem_range]
  constructor
  · tauto
  · rintro ⟨hb,hc,hd,hs⟩
    exact ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,
      hb,hc,hd,hs⟩

variable (n : ℕ) [NeZero n]

def marksOfAnchor (k : AnchorLengths) : Tup n :=
  let e : ℕ := n - k.2.2.2.2
  (((k.1+1 : ℕ) : Fin n),
   ((k.1+k.2.1+1 : ℕ) : Fin n),
   ((k.1+k.2.1+k.2.2.1+1 : ℕ) : Fin n),
   (e : Fin n))

def anchorOfMarks (m : Tup n) : AnchorLengths :=
  ((m.1 : ℕ)-1,
   (m.2.1 : ℕ)-(m.1 : ℕ),
   (m.2.2.1 : ℕ)-(m.2.1 : ℕ),
   (if (m.2.2.2 : ℕ)=0 then n-(m.2.2.1 : ℕ)
      else (m.2.2.2 : ℕ)-(m.2.2.1 : ℕ)),
   (if (m.2.2.2 : ℕ)=0 then 0 else n-(m.2.2.2 : ℕ)))

theorem mem_anchorMarks_iff (a b c d : Fin n) :
    (a,b,c,d) ∈ anchorMarks n ↔
      0 < (a : ℕ) ∧ (a : ℕ) < b ∧ (b : ℕ) < c ∧
      ((d : ℕ)=0 ∨ (c : ℕ)<d) := by
  simp only [anchorMarks,Finset.mem_filter,mem_positiveMarks_iff,
    anchorLast]
  simp only [gap_eq]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  constructor
  · rintro ⟨⟨hs,h1,h2,h3,h4⟩,he⟩
    split_ifs at hs h1 h2 h3 h4 <;> omega
  · intro he
    constructor
    · split_ifs <;> omega
    · omega

theorem marksOfAnchor_mem {k : AnchorLengths}
    (hk : k ∈ anchorLengths n) : marksOfAnchor n k ∈ anchorMarks n := by
  obtain ⟨p,b,c,d,q⟩ := k
  rw [mem_anchorLengths_iff] at hk
  obtain ⟨hb,hc,hd,hs⟩ := hk
  have hn : 0 < n := NeZero.pos n
  have hp : p+1 < n := by omega
  have hpb : p+b+1 < n := by omega
  have hpbc : p+b+c+1 < n := by omega
  have hq : q < n := by omega
  have hlast : ((((n-q : ℕ) : Fin n) : ℕ)) = if q=0 then 0 else n-q := by
    rw [Fin.val_natCast]
    by_cases h : q=0
    · simp [h]
    · simp only [if_neg h]
      exact Nat.mod_eq_of_lt (by omega)
  rw [mem_anchorMarks_iff]
  simp only [marksOfAnchor,Fin.val_natCast,
    Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hpb,
    Nat.mod_eq_of_lt hpbc,hlast]
  by_cases h : q=0 <;> simp [h] <;> omega

theorem anchorOfMarks_mem {m : Tup n}
    (hm : m ∈ anchorMarks n) : anchorOfMarks n m ∈ anchorLengths n := by
  obtain ⟨a,b,c,d⟩ := m
  rw [mem_anchorMarks_iff] at hm
  obtain ⟨ha,hab,hbc,hd⟩ := hm
  rw [mem_anchorLengths_iff]
  simp only [anchorOfMarks]
  rcases hd with h0 | hlt
  · simp [h0]
    omega
  · simp [show (d : ℕ) ≠ 0 by omega]
    omega

theorem anchorOfMarks_marksOfAnchor {k : AnchorLengths}
    (hk : k ∈ anchorLengths n) :
    anchorOfMarks n (marksOfAnchor n k) = k := by
  obtain ⟨p,b,c,d,q⟩ := k
  rw [mem_anchorLengths_iff] at hk
  obtain ⟨hb,hc,hd,hs⟩ := hk
  have hn : 0 < n := NeZero.pos n
  have hp : p+1 < n := by omega
  have hpb : p+b+1 < n := by omega
  have hpbc : p+b+c+1 < n := by omega
  have hlast : ((((n-q : ℕ) : Fin n) : ℕ)) = if q=0 then 0 else n-q := by
    rw [Fin.val_natCast]
    by_cases h : q=0
    · simp [h]
    · simp only [if_neg h]
      exact Nat.mod_eq_of_lt (by omega)
  simp only [anchorOfMarks,marksOfAnchor,Fin.val_natCast,
    Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hpb,
    Nat.mod_eq_of_lt hpbc,hlast]
  by_cases h : q=0
  · simp [h]
    omega
  · have hnq : n-q ≠ 0 := by omega
    simp [h,hnq]
    omega

theorem marksOfAnchor_anchorOfMarks {m : Tup n}
    (hm : m ∈ anchorMarks n) :
    marksOfAnchor n (anchorOfMarks n m) = m := by
  obtain ⟨a,b,c,d⟩ := m
  rw [mem_anchorMarks_iff] at hm
  obtain ⟨ha,hab,hbc,hd⟩ := hm
  apply Prod.ext
  · apply Fin.ext
    simp only [marksOfAnchor,anchorOfMarks,Fin.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  apply Prod.ext
  · apply Fin.ext
    simp only [marksOfAnchor,anchorOfMarks,Fin.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  apply Prod.ext
  · apply Fin.ext
    simp only [marksOfAnchor,anchorOfMarks,Fin.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · apply Fin.ext
    simp only [marksOfAnchor,anchorOfMarks,Fin.val_natCast]
    rcases hd with h0 | hlt
    · simp [h0]
    · simp only [if_neg (show (d : ℕ) ≠ 0 by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

theorem sum_anchorMarks_eq_lengths {M : Type*} [AddCommMonoid M]
    (F : Tup n → M) :
    ∑ m ∈ anchorMarks n, F m =
      ∑ k ∈ anchorLengths n, F (marksOfAnchor n k) :=
  Finset.sum_nbij' (anchorOfMarks n) (marksOfAnchor n)
    (fun _ hm => anchorOfMarks_mem n hm)
    (fun _ hk => marksOfAnchor_mem n hk)
    (fun _ hm => marksOfAnchor_anchorOfMarks n hm)
    (fun _ hk => anchorOfMarks_marksOfAnchor n hk)
    (fun _ hm => congrArg F (marksOfAnchor_anchorOfMarks n hm).symm)

end
end YMEYM.CyclicGradient103
