import YMEYM.CyclicK4Direct

/-! Exact first-block interpretation of a consecutive K segment. -/
set_option autoImplicit false
namespace YMEYM.CyclicK4Semantic

noncomputable section
open CayleyTrees ChiralAction CyclicK4Rooted CyclicK4Direct
open scoped Fin.NatCast Fin.CommRing

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (P : V)

/-- The differentiated mark of a nonempty segment is its first primitive
block, and the segment's sign is the one in the finite K coefficient. -/
theorem Ksegment_eq_KwordTerm_segment (p : List (List V)) [NeZero p.length]
    (o k : ℕ) (h : o + (2 * k + 1) ≤ p.length) :
    Ksegment B P p (o : Fin p.length) o k =
      KwordTerm B P (segment p o (2 * k + 1)) := by
  have ho : o < p.length := by omega
  have hlen : (segment p o (2 * k + 1)).length = 2 * k + 1 := by
    simp only [CyclicK4Direct.segment, List.length_take, List.length_drop]
    omega
  have hexp : ((segment p o (2 * k + 1)).length - 1) / 2 = k := by omega
  have hmark : ((o : Fin p.length) : ℕ) = o := by
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt ho]
  have hfirst :
      tAt B P p.length p (o : Fin p.length) =
        tBlock B P ((segment p o (2 * k + 1)).headD []) := by
    have hm : o < (p.map (tBlock B P)).length := by simpa using ho
    simp only [tAt, hmark]
    rw [List.getD_eq_getElem _ _ hm, List.getElem_map]
    rw [CyclicK4Direct.segment, List.drop_eq_getElem_cons ho]
    simp only [List.take_succ_cons]
    rfl
  simp only [Ksegment, KwordTerm, hexp, hfirst]

theorem marks_zero_offsets (r : ℕ) [NeZero r] (k : ℕ × ℕ × ℕ × ℕ) :
    marks r k (0 : Fin r) =
      ((0 : Fin r), (gap1 k : Fin r),
        ((gap1 k + gap2 k : ℕ) : Fin r),
        ((gap1 k + gap2 k + gap3 k : ℕ) : Fin r)) := by
  simp [marks, gap1, gap2, gap3, Nat.cast_add]

/-- Every term of the explicit quartic is a product of four actual finite
`Kcoeff` summands on four consecutive nonempty K words. -/
theorem fourKSegments_eq_KwordTerm_sum (p : List (List V)) [NeZero p.length] :
    fourKSegments B P p =
      ∑ k ∈ Kset p.length,
        KwordTerm B P (segment p 0 (gap1 k)) *
        KwordTerm B P (segment p (gap1 k) (gap2 k)) *
        KwordTerm B P (segment p (gap1 k + gap2 k) (gap3 k)) *
        KwordTerm B P (segment p (gap1 k + gap2 k + gap3 k) (gap4 k)) := by
  unfold fourKSegments
  apply Finset.sum_congr rfl
  intro k hk
  have hsum := gaps_sum p.length k hk
  have h1 : 0 + gap1 k ≤ p.length := by omega
  have h2 : gap1 k + gap2 k ≤ p.length := by
    simp only [gap1, gap2, gap3, gap4] at hsum ⊢
    omega
  have h3 : gap1 k + gap2 k + gap3 k ≤ p.length := by
    simp only [gap1, gap2, gap3, gap4] at hsum ⊢
    omega
  rw [marks_zero_offsets]
  simp only [gap1, gap2, gap3, gap4] at h1 h2 h3 hsum ⊢
  have hseg1 : Ksegment B P p (0 : Fin p.length) 0 k.1 =
      KwordTerm B P (segment p 0 (2 * k.1 + 1)) := by
    simpa only [Nat.cast_zero] using Ksegment_eq_KwordTerm_segment B P p 0 k.1 h1
  rw [hseg1,
    Ksegment_eq_KwordTerm_segment B P p (2 * k.1 + 1) k.2.1 h2,
    Ksegment_eq_KwordTerm_segment B P p
      ((2 * k.1 + 1) + (2 * k.2.1 + 1)) k.2.2.1 h3,
    Ksegment_eq_KwordTerm_segment B P p
      ((2 * k.1 + 1) + (2 * k.2.1 + 1) + (2 * k.2.2.1 + 1)) k.2.2.2
        (by omega)]

end
end YMEYM.CyclicK4Semantic
