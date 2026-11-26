import YMEYM.CyclicCoefficient103

/-! Positional bijection between a cyclic start plus four positive block
lengths and the four ordered positive-gap marks on the cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace YMEYM.CyclicGradient103
noncomputable section
open ChiralAction
open scoped Fin.NatCast Fin.CommRing

abbrev FourLengths := ℕ × ℕ × ℕ × ℕ

def lengths4 (n : ℕ) : Finset FourLengths :=
  let s := Finset.range (n + 1)
  (s ×ˢ (s ×ˢ (s ×ˢ s))).filter fun k =>
    0 < k.1 ∧ 0 < k.2.1 ∧ 0 < k.2.2.1 ∧ 0 < k.2.2.2 ∧
      k.1 + k.2.1 + k.2.2.1 + k.2.2.2 = n

theorem mem_lengths4_iff (n : ℕ) (a b c d : ℕ) :
    (a,b,c,d) ∈ lengths4 n ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b+c+d=n := by
  simp only [lengths4, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · tauto
  · intro h
    rcases h with ⟨ha,hb,hc,hd,hs⟩
    exact ⟨⟨by omega, by omega, by omega, by omega⟩,
      ha,hb,hc,hd,hs⟩

variable (n : ℕ) [NeZero n]

def marksOfLengths (j : Fin n) (k : FourLengths) : Tup n :=
  (j, j + (k.1 : Fin n),
    j + (k.1 : Fin n) + (k.2.1 : Fin n),
    j + (k.1 : Fin n) + (k.2.1 : Fin n) + (k.2.2.1 : Fin n))

def lengthsOfMarks (p : Tup n) : FourLengths :=
  (gap n p.1 p.2.1, gap n p.2.1 p.2.2.1,
    gap n p.2.2.1 p.2.2.2, gap n p.2.2.2 p.1)

def startAndLengths (p : Tup n) : Fin n × FourLengths :=
  (p.1, lengthsOfMarks n p)

theorem marksOfLengths_mem {k : FourLengths} (hk : k ∈ lengths4 n)
    (j : Fin n) : marksOfLengths n j k ∈ positiveMarks n := by
  obtain ⟨a,b,c,d⟩ := k
  rw [mem_lengths4_iff] at hk
  obtain ⟨ha,hb,hc,hd,hs⟩ := hk
  have h1 : gap n j (j + (a : Fin n)) = a := gap_add n j a (by omega)
  have h2 : gap n (j + (a : Fin n)) (j + (a : Fin n) + (b : Fin n)) = b :=
    gap_add n _ b (by omega)
  have h3 : gap n (j + (a : Fin n) + (b : Fin n))
      (j + (a : Fin n) + (b : Fin n) + (c : Fin n)) = c :=
    gap_add n _ c (by omega)
  have hfin : j + (a : Fin n) + (b : Fin n) + (c : Fin n) +
      (d : Fin n) = j := by
    have hsum : a+b+c+d=n := hs
    calc
      _ = j + ((a+b+c+d : ℕ) : Fin n) := by push_cast; ring
      _ = j := by rw [hsum, Fin.natCast_self, add_zero]
  have h4 : gap n (j + (a : Fin n) + (b : Fin n) + (c : Fin n)) j = d :=
    gap_eq_of_add n _ _ d (by omega) hfin
  change (j, j + (a : Fin n), j + (a : Fin n) + (b : Fin n),
    j + (a : Fin n) + (b : Fin n) + (c : Fin n)) ∈ positiveMarks n
  rw [mem_positiveMarks_iff, h1,h2,h3,h4]
  exact ⟨hs,ha,hb,hc,hd⟩

theorem startAndLengths_mem {p : Tup n} (hp : p ∈ positiveMarks n) :
    startAndLengths n p ∈ (Finset.univ : Finset (Fin n)) ×ˢ lengths4 n := by
  obtain ⟨a,b,c,d⟩ := p
  rw [mem_positiveMarks_iff] at hp
  rcases hp with ⟨hs,h1,h2,h3,h4⟩
  rw [Finset.mem_product]
  refine ⟨Finset.mem_univ _, ?_⟩
  exact (mem_lengths4_iff n _ _ _ _).mpr ⟨h1,h2,h3,h4,hs⟩

theorem startAndLengths_marks {k : FourLengths} (hk : k ∈ lengths4 n)
    (j : Fin n) : startAndLengths n (marksOfLengths n j k) = (j,k) := by
  obtain ⟨a,b,c,d⟩ := k
  rw [mem_lengths4_iff] at hk
  obtain ⟨ha,hb,hc,hd,hs⟩ := hk
  have hmem := marksOfLengths_mem n
    ((mem_lengths4_iff n a b c d).mpr ⟨ha,hb,hc,hd,hs⟩) j
  rw [mem_positiveMarks_iff] at hmem
  simp only [startAndLengths, marksOfLengths, lengthsOfMarks,
    hmem.2.1, Prod.mk.injEq, true_and]
  have h1 := gap_add n j a (by omega)
  have h2 := gap_add n (j + (a : Fin n)) b (by omega)
  have h3 := gap_add n (j + (a : Fin n) + (b : Fin n)) c (by omega)
  simp [h1,h2,h3]
  have hfin : j + (a : Fin n) + (b : Fin n) + (c : Fin n) +
      (d : Fin n) = j := by
    calc
      _ = j + ((a+b+c+d : ℕ) : Fin n) := by push_cast; ring
      _ = j := by rw [hs, Fin.natCast_self, add_zero]
  exact gap_eq_of_add n _ _ d (by omega) hfin

theorem marks_startAndLengths {p : Tup n} (hp : p ∈ positiveMarks n) :
    marksOfLengths n (startAndLengths n p).1 (startAndLengths n p).2 = p := by
  obtain ⟨a,b,c,d⟩ := p
  have h1 := eq_add_gap n a b
  have h2 := eq_add_gap n b c
  have h3 := eq_add_gap n c d
  simp only [marksOfLengths, startAndLengths, lengthsOfMarks]
  simp only [← h1, ← h2, ← h3]

theorem sum_lengths4_eq_marks {M : Type*} [AddCommMonoid M]
    (F : Tup n → M) :
    ∑ x ∈ ((Finset.univ : Finset (Fin n)) ×ˢ lengths4 n),
      F (marksOfLengths n x.1 x.2) =
    ∑ p ∈ positiveMarks n, F p :=
  Finset.sum_nbij' (fun x => marksOfLengths n x.1 x.2)
    (startAndLengths n)
    (fun x hx => marksOfLengths_mem n (Finset.mem_product.mp hx).2 x.1)
    (fun _ hp => startAndLengths_mem n hp)
    (fun x hx => startAndLengths_marks n (Finset.mem_product.mp hx).2 x.1)
    (fun _ hp => marks_startAndLengths n hp)
    (fun _ _ => rfl)

end
end YMEYM.CyclicGradient103
