import YMEYM.CyclicAnchorLengths103

/-! Weight preservation for the anchor-last mark and two-cut encodings. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace YMEYM.CyclicGradient103

noncomputable section
open ChiralAction
open scoped Fin.NatCast Fin.CommRing

variable {α K : Type*} [CommSemiring K]

theorem markSegment_increasing (H : List α) [NeZero H.length]
    (i j : Fin H.length) (hij : (i : ℕ) < j) :
    markSegment H i j = segment H i.val (j.val-i.val) := by
  have hi : i.val ≤ H.length := i.isLt.le
  have hlen : j.val-i.val ≤ (H.drop i.val).length := by
    simp only [List.length_drop]
    omega
  rw [markSegment,gap_eq]
  simp only [if_pos hij.le]
  rw [List.rotate_eq_drop_append_take hi]
  simp only [segment]
  exact List.take_append_of_le_length hlen

theorem segment_cons_succ (a : α) (S : List α) (o l : ℕ) :
    segment (a::S) (o+1) l = segment S o l := by
  simp [segment,List.drop_succ_cons]

theorem segment_drop_take (S : List α) (p m o l : ℕ)
    (hol : o+l ≤ m) :
    segment ((S.drop p).take m) o l = segment S (p+o) l := by
  simp only [segment,List.drop_take,List.take_take,List.drop_drop]
  rw [min_eq_left (by omega)]

theorem markSegment_cons_succ (a : α) (S : List α) (o l : ℕ)
    (hl : 0 < l)
    (ho : o+1 < (a::S).length)
    (hol : o+l+1 < (a::S).length) :
    markSegment (a::S)
      (((o+1 : ℕ) : Fin (a::S).length))
      (((o+l+1 : ℕ) : Fin (a::S).length)) =
      segment S o l := by
  have hlt :
      ((((o+1 : ℕ) : Fin (a::S).length) : ℕ)) <
      ((((o+l+1 : ℕ) : Fin (a::S).length) : ℕ)) := by
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt ho,
      Nat.mod_eq_of_lt hol]
    omega
  rw [markSegment_increasing (a::S) _ _ hlt]
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt hol]
  have he : o+l+1-(o+1)=l := by omega
  rw [he]
  exact segment_cons_succ a S o l

theorem markSegment_cons_to_zero (a : α) (S : List α) (o : ℕ)
    (ho : o+1 < (a::S).length) [NeZero (a::S).length] :
    markSegment (a::S)
      (((o+1 : ℕ) : Fin (a::S).length)) 0 = S.drop o := by
  let H := a::S
  have hval : ((((o+1 : ℕ) : Fin H.length) : ℕ))=o+1 := by
    rw [Fin.val_natCast,Nat.mod_eq_of_lt ho]
  have hgap : gap H.length (((o+1 : ℕ) : Fin H.length)) 0 = S.length-o := by
    rw [gap_eq,hval]
    change (if o+1 ≤ 0 then 0-(o+1) else 0+(S.length+1)-(o+1)) =
      S.length-o
    split_ifs <;> omega
  change markSegment H (((o+1 : ℕ) : Fin H.length)) 0 = _
  rw [markSegment,hgap,List.rotate_eq_drop_append_take (by omega),hval]
  simp only [H,List.drop_succ_cons]
  have hlen : (S.drop o).length=S.length-o := by simp
  rw [List.take_append_of_le_length (by rw [hlen])]
  exact List.take_of_length_le (by rw [hlen])

theorem markSegment_cons_wrap (a : α) (S : List α) (p q : ℕ)
    (hpq : p+q < S.length) [NeZero (a::S).length] :
    markSegment (a::S)
      ((((a::S).length-q : ℕ) : Fin (a::S).length))
      (((p+1 : ℕ) : Fin (a::S).length)) =
      S.drop (S.length-q) ++ [a] ++ S.take p := by
  let H := a::S
  have hn : H.length = S.length+1 := rfl
  have hp : p+1 < H.length := by omega
  have hq : q ≤ S.length := by omega
  by_cases hq0 : q=0
  · subst q
    have hzero : (((H.length : ℕ) : Fin H.length)) = 0 := by simp
    have hgap : gap H.length (0 : Fin H.length)
        (((p+1 : ℕ) : Fin H.length)) = p+1 := by
      simpa using gap_add H.length 0 (p+1) (by omega)
    change markSegment H (((H.length : ℕ) : Fin H.length))
      (((p+1 : ℕ) : Fin H.length)) = _
    rw [hzero,markSegment,hgap]
    simp [H]
  · have hqpos : 0<q := by omega
    have hlast : ((((H.length-q : ℕ) : Fin H.length) : ℕ)) = H.length-q := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    have hfirst : ((((p+1 : ℕ) : Fin H.length) : ℕ)) = p+1 := by
      rw [Fin.val_natCast,Nat.mod_eq_of_lt hp]
    have horder : p+1 < H.length-q := by omega
    have hgap : gap H.length
        ((((H.length-q : ℕ) : Fin H.length)))
        (((p+1 : ℕ) : Fin H.length)) = p+q+1 := by
      rw [gap_eq,hlast,hfirst]
      simp only [if_neg (show ¬ H.length-q ≤ p+1 by omega)]
      omega
    change markSegment H ((((H.length-q : ℕ) : Fin H.length)))
      (((p+1 : ℕ) : Fin H.length)) = _
    rw [markSegment,hgap]
    rw [List.rotate_eq_drop_append_take (by omega)]
    rw [hlast]
    have he : H.length-q = S.length-q+1 := by omega
    rw [he]
    simp only [H,List.drop_succ_cons]
    rw [List.take_append]
    have hlen : (S.drop (S.length-q)).length=q := by
      simp only [List.length_drop]
      omega
    have hx : (S.drop (S.length-q)).take (p+q+1) =
        S.drop (S.length-q) := by
      apply List.take_of_length_le
      rw [hlen]
      omega
    rw [hx,hlen]
    have hdiff : p+q+1-q=p+1 := by omega
    rw [hdiff,List.take_take]
    have hmin : min (p+1) (S.length-q+1) = p+1 := by omega
    rw [hmin]
    simp

def anchorLengthWeight (L : List α → K) (a : α) (S : List α)
    (k : AnchorLengths) : K :=
  L (segment S k.1 k.2.1) *
    L (segment S (k.1+k.2.1) k.2.2.1) *
      L (segment S (k.1+k.2.1+k.2.2.1) k.2.2.2.1) *
        L (S.drop (S.length-k.2.2.2.2) ++ [a] ++ S.take k.1)

theorem markedWeight_anchor_eq_lengthWeight (L : List α → K)
    (a : α) (S : List α) [NeZero (a::S).length]
    {k : AnchorLengths} (hk : k ∈ anchorLengths (a::S).length) :
    markedWeight (a::S) L (marksOfAnchor (a::S).length k) =
      anchorLengthWeight L a S k := by
  obtain ⟨p,b,c,d,q⟩ := k
  rw [mem_anchorLengths_iff] at hk
  obtain ⟨hb,hc,hd,hs⟩ := hk
  have h1bound : p+1 < (a::S).length := by omega
  have h2bound : p+b+1 < (a::S).length := by omega
  have h3bound : p+b+c+1 < (a::S).length := by omega
  have hend : p+b+c+d+1 = (a::S).length-q := by omega
  have hsum : p+q < S.length := by
    have hn : (a::S).length=S.length+1 := by simp
    omega
  have h1 : markSegment (a::S)
      (((p+1 : ℕ) : Fin (a::S).length))
      (((p+b+1 : ℕ) : Fin (a::S).length)) = segment S p b :=
    markSegment_cons_succ a S p b hb h1bound h2bound
  have h2 : markSegment (a::S)
      (((p+b+1 : ℕ) : Fin (a::S).length))
      (((p+b+c+1 : ℕ) : Fin (a::S).length)) = segment S (p+b) c := by
    simpa [Nat.add_assoc] using
      markSegment_cons_succ a S (p+b) c hc h2bound h3bound
  have h3 : markSegment (a::S)
      (((p+b+c+1 : ℕ) : Fin (a::S).length))
      (((((a::S).length-q : ℕ) : Fin (a::S).length))) =
      segment S (p+b+c) d := by
    by_cases hq0 : q=0
    · subst q
      have hzero : (((((a::S).length : ℕ) : Fin (a::S).length))) = 0 := by simp
      simp only [Nat.sub_zero]
      rw [hzero]
      have htail := markSegment_cons_to_zero a S (p+b+c) h3bound
      rw [htail]
      have he : d=S.length-(p+b+c) := by
        have hn : (a::S).length=S.length+1 := by simp
        omega
      rw [he]
      simp [segment]
    · rw [← hend]
      simpa [Nat.add_assoc] using
        markSegment_cons_succ a S (p+b+c) d hd h3bound (by omega)
  have h4 : markSegment (a::S)
      (((((a::S).length-q : ℕ) : Fin (a::S).length)))
      (((p+1 : ℕ) : Fin (a::S).length)) =
      S.drop (S.length-q) ++ [a] ++ S.take p :=
    markSegment_cons_wrap a S p q hsum
  simpa only [markedWeight,marksOfAnchor,anchorLengthWeight,
    h1,h2,h3,h4]

end
end YMEYM.CyclicGradient103
