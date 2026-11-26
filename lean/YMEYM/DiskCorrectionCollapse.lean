import YMEYM.DiskLeadingCollapse

/-! Actual corrected BG endpoint collapse. This component does not assume disk
locality, factorization, monodromy, or an identification with a polynomial period. -/
set_option autoImplicit false
namespace YMEYM.DiskCorrectionCollapse
open DiskPeriodBG DiskPeriodHomogeneity DiskLeadingCollapse DiskKernelRows CayleyRowIdentity
variable {K : Type*} [Field K]

theorem quadratic_correction_collapse (s : ℕ → ℕ → K) (a x : ℕ) (u v : List ℕ)
    (ha : a ∉ u) (hx : x ∉ a::u) :
    (quadPart (phi s) ((a::u)++[x]) (x::a::v)).2 = -(phi s (a::u) (a::v)).2 := by
  have hxa : a ≠ x := by intro h; subst a; exact hx (by simp)
  have zleft : ∀ A : List ℕ, (∀ i ∈ A,i ∈ a::u) → ∀ B : List ℕ, x∈B → phi s A B=(0,0) := by
    intro A hA B hB
    exact phi_zero_missing s A B x (fun h => hx (hA x h)) hB
  have inner : ∀ p ∈ decomp2 (a::u),
      (((decomp2 (x::a::v)).map fun q =>
        ((phi s p.1 q.1).1*(phi s (p.2++[x]) q.2).2 + (phi s p.1 q.1).2*(phi s (p.2++[x]) q.2).1) -
        ((phi s p.1 q.2).1*(phi s (p.2++[x]) q.1).2 + (phi s p.1 q.2).2*(phi s (p.2++[x]) q.1).1)).sum)=0 := by
    intro p hp
    obtain ⟨hp1,hp2,hpEq⟩ := decomp2_spec _ _ hp
    have hsub : ∀ i ∈ p.1,i ∈ a::u := by
      intro i hi
      exact hpEq ▸ List.mem_append_left p.2 hi
    rw [decomp2_cons x (a::v) (by simp)]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    have hz := zleft p.1 hsub [x] (by simp)
    have hz' := phi_zero_length s (p.2++[x]) [x] (by
      have h := List.length_pos_iff.mpr hp2
      simp only [List.length_append,List.length_cons,List.length_nil];omega)
    rw [hz,hz']
    simp only [zero_mul,mul_zero,sub_zero,zero_add,add_zero]
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    rw [zleft p.1 hsub (x::q.1) (by simp)]
    have ha' : a ∉ p.2++[x] := by simp [head_not_right ha hp,hxa]
    rw [phi_zero_missing s (p.2++[x]) (x::q.1) a ha'
      (by simp [head_mem_left hq])]
    simp
  have last : (((decomp2 (x::a::v)).map fun q =>
        ((phi s (a::u) q.1).1*(phi s [x] q.2).2 + (phi s (a::u) q.1).2*(phi s [x] q.2).1) -
        ((phi s (a::u) q.2).1*(phi s [x] q.1).2 + (phi s (a::u) q.2).2*(phi s [x] q.1).1)).sum) =
      -(phi s (a::u) (a::v)).2 := by
    rw [decomp2_cons x (a::v) (by simp)]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    rw [phi_zero_missing s (a::u) [x] x hx (by simp),phi_single s x x]
    simp only [ite_true,zero_mul,mul_zero,mul_one,add_zero,zero_add,zero_sub]
    have hz : (((decomp2 (a::v)).map fun q =>
        ((phi s (a::u) (x::q.1)).1*(phi s [x] q.2).2 + (phi s (a::u) (x::q.1)).2*(phi s [x] q.2).1) -
        ((phi s (a::u) q.2).1*(phi s [x] (x::q.1)).2 + (phi s (a::u) q.2).2*(phi s [x] (x::q.1)).1)).sum)=0 := by
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      rw [phi_zero_missing s (a::u) (x::q.1) x hx (by simp)]
      rw [phi_zero_length s [x] (x::q.1) (by
        have h := List.length_pos_iff.mpr (decomp2_spec _ _ hq).1
        simp only [List.length_cons,List.length_nil];omega)]
      simp
    rw [hz,add_zero]
  simp only [quadPart,snd_list_sum,List.map_map,Function.comp_def]
  rw [decomp2_snoc (a::u) x (by simp)]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.map_map,Function.comp_def]
  rw [last]
  have hz : (((decomp2 (a::u)).map fun p =>
      (((decomp2 (x::a::v)).map fun q =>
        ((phi s p.1 q.1).1*(phi s (p.2++[x]) q.2).2 + (phi s p.1 q.1).2*(phi s (p.2++[x]) q.2).1) -
        ((phi s p.1 q.2).1*(phi s (p.2++[x]) q.1).2 + (phi s p.1 q.2).2*(phi s (p.2++[x]) q.1).1)).sum)).sum)=0 := by
    exact List.sum_eq_zero (by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact inner p hp)
  rw [hz,zero_add]


/-- A unique first letter cannot occur after a nonempty initial block. -/
theorem head_split_exclusion {a : ℕ} {u U V : List ℕ}
    (ha : a ∉ u) (hU : U ≠ []) (he : U ++ V = a :: u) : a ∉ V := by
  cases U with
  | nil => exact (hU rfl).elim
  | cons b U =>
    have ht : U ++ V = u := (List.cons.inj he).2
    intro h
    exact ha (ht ▸ List.mem_append_right U h)

theorem last_split_exclusion {x : ℕ} {w U V : List ℕ}
    (hx : x ∉ w) (hV : V ≠ []) (he : U ++ V = w ++ [x]) : x ∉ U := by
  have hr : V.reverse ++ U.reverse = x :: w.reverse := by
    simpa using congrArg List.reverse he
  have h := head_split_exclusion (by simpa using hx)
    (show V.reverse ≠ [] by simpa using hV) hr
  simpa using h

theorem second_letter_in_first_two {x a : ℕ} {v U V W : List ℕ}
    (hU : U ≠ []) (hV : V ≠ []) (he : U ++ V ++ W = x :: a :: v) :
    a ∈ U ∨ a ∈ V := by
  cases U with
  | nil => exact (hU rfl).elim
  | cons b U =>
    cases U with
    | nil =>
      cases V with
      | nil => exact (hV rfl).elim
      | cons c V =>
        have hc : c = a := (List.cons.inj (List.cons.inj he).2).1
        simp [hc]
    | cons c U =>
      have hc : c = a := (List.cons.inj (List.cons.inj he).2).1
      simp [hc]

/-- The literal sixteen-term quartic BG vertex vanishes at this endpoint
orientation. This is an all-word support theorem, without channel assumptions. -/
theorem quartic_endpoint_zero (s : ℕ → ℕ → K) (a x : ℕ) (u v : List ℕ)
    (ha : a ∉ u) (hx : x ∉ a :: u) :
    quartPart (phi s) ((a :: u) ++ [x]) (x :: a :: v) = 0 := by
  have hxa : a ≠ x := by intro h; subst a; exact hx (by simp)
  unfold quartPart
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hA1,hA2,hA3,hA4,hAe⟩ := decomp4_spec hA
  have ha' : a ∉ u ++ [x] := by simp [ha,hxa]
  have han := head_split_exclusion ha' hA1
    (show A.1 ++ (A.2.1 ++ A.2.2.1 ++ A.2.2.2) = a :: (u ++ [x]) by
      simpa [List.append_assoc] using hAe)
  have hxn := last_split_exclusion hx hA4 hAe
  simp only [List.mem_append, not_or] at han hxn
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hB1,hB2,hB3,hB4,hBe⟩ := decomp4_spec hB
  have hxB : x ∈ B.1 := by
    cases hb : B.1 with
    | nil => exact (hB1 hb).elim
    | cons b t =>
      rw [hb] at hBe
      have hb' : b = x := (List.cons.inj hBe).1
      simp [hb']
  have z11 := phi_zero_missing s A.1 B.1 x hxn.1.1 hxB
  have z21 := phi_zero_missing s A.2.1 B.1 x hxn.1.2 hxB
  have z31 := phi_zero_missing s A.2.2.1 B.1 x hxn.2 hxB
  have hab := second_letter_in_first_two hB1 hB2
    (show B.1 ++ B.2.1 ++ (B.2.2.1 ++ B.2.2.2) = x :: a :: v by
      simpa [List.append_assoc] using hBe)
  rcases hab with hab | hab
  · have z41 := phi_zero_missing s A.2.2.2 B.1 a han.2 hab
    simp [z11,z21,z31,z41]
  · have z22 := phi_zero_missing s A.2.1 B.2.1 a han.1.1 hab
    have z32 := phi_zero_missing s A.2.2.1 B.2.1 a han.1.2 hab
    simp [z11,z21,z31,z22,z32]

/-- Actual second-order amputated disk integral: only the cubic boundary
vertex remains besides the shorter current. No root propagator is cancelled. -/
theorem numerator_correction_collapse (s : ℕ → ℕ → K) (a x : ℕ) (u v : List ℕ)
    (ha : a ∉ u) (hx : x ∉ a :: u) :
    (numer s ((a :: u) ++ [x]) (x :: a :: v)).2 =
      -(phi s (a :: u) (a :: v)).2 +
      cubPart s (phi s) ((a :: u) ++ [x]) (x :: a :: v) := by
  rw [numer,numerAux,quadratic_correction_collapse s a x u v ha hx,
    quartic_endpoint_zero s a x u v ha hx,add_zero]

theorem sum_decomp2_last (w : List ℕ) (x : ℕ) (hw : w ≠ []) (f : List ℕ → K) :
    ((decomp2 (w ++ [x])).map fun p => if p.2 = [x] then f p.1 else 0).sum = f w := by
  rw [decomp2_snoc w x hw]
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_true,add_zero]
  have hz : ((decomp2 w).map fun p => if p.2 ++ [x] = [x] then f p.1 else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    have hn : p.2 ++ [x] ≠ [x] := by
      intro h
      have hl := congrArg List.length h
      have hpne := List.length_pos_iff.mpr (decomp2_spec _ _ hp).2.1
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    simp [hn]
  rw [hz,zero_add]

theorem sum_decomp3_last (w : List ℕ) (x : ℕ) (hw : w ≠ [])
    (f : List ℕ → List ℕ → K) :
    ((decomp3 (w ++ [x])).map fun p => if p.2.2 = [x] then f p.1 p.2.1 else 0).sum =
      ((decomp2 w).map fun p => f p.1 p.2).sum := by
  simp only [decomp3,sum_map_flatMap,List.map_map,Function.comp_def]
  rw [decomp2_snoc w x hw]
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,decomp2,add_zero]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact sum_decomp2_last p.2 x (decomp2_spec _ _ hp).2.1 (f p.1)

theorem sum_decomp3_first (w : List ℕ) (x : ℕ) (hw : w ≠ [])
    (f : List ℕ → List ℕ → K) :
    ((decomp3 (x :: w)).map fun p => if p.1 = [x] then f p.2.1 p.2.2 else 0).sum =
      ((decomp2 w).map fun p => f p.1 p.2).sum := by
  simp only [decomp3,sum_map_flatMap,List.map_map,Function.comp_def]
  rw [decomp2_cons x w hw]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,ite_true]
  have hz : ((decomp2 w).map fun p =>
      ((decomp2 p.2).map fun q => if x :: p.1 = [x] then f q.1 q.2 else 0).sum).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    have hn : x :: p.1 ≠ [x] := by simpa using (decomp2_spec _ _ hp).1
    simp [hn]
  rw [hz,add_zero]

theorem first_block_cases {x a : ℕ} {v U V : List ℕ}
    (hU : U ≠ []) (he : U ++ V = x :: a :: v) : U = [x] ∨ a ∈ U := by
  cases U with
  | nil => exact (hU rfl).elim
  | cons b U =>
    have hb : b = x := (List.cons.inj he).1
    cases U with
    | nil => simp [hb]
    | cons c U =>
      have hc : c = a := (List.cons.inj (List.cons.inj he).2).1
      simp [hc]

theorem phi_single_right (s : ℕ → ℕ → K) (A : List ℕ) (x : ℕ) :
    phi s A [x] = if A = [x] then (1,0) else (0,0) := by
  by_cases h : A = [x]
  · subst A; simp [phi_single]
  · rw [if_neg h]
    apply phi_zero_of_not_perm
    intro hp
    exact h (by simpa using hp.symm)

theorem cubic_endpoint_reduced (s : ℕ → ℕ → K) (a x : ℕ) (u v : List ℕ)
    (ha : a ∉ u) (hx : x ∉ a :: u) :
    cubPart s (phi s) ((a :: u) ++ [x]) (x :: a :: v) =
      ((decomp3 ((a :: u) ++ [x])).map fun A =>
        ((decomp3 (x :: a :: v)).map fun B =>
          kdot s A.2.1 A.2.2 * (phi s A.1 B.2.1).1 *
            (phi s A.2.1 B.2.2).1 * (phi s A.2.2 B.1).1).sum).sum := by
  have hxa : a ≠ x := by intro h; subst a; exact hx (by simp)
  unfold cubPart
  congr 1
  apply List.map_congr_left
  intro A hA
  obtain ⟨hA1,hA2,hA3,hAe⟩ := decomp3_spec hA
  have ha' : a ∉ u ++ [x] := by simp [ha,hxa]
  have han := head_split_exclusion ha' hA1
    (show A.1 ++ (A.2.1 ++ A.2.2) = a :: (u ++ [x]) by
      simpa [List.append_assoc] using hAe)
  have hxn := last_split_exclusion hx hA3 hAe
  simp only [List.mem_append,not_or] at han hxn
  congr 1
  apply List.map_congr_left
  intro B hB
  obtain ⟨hB1,hB2,hB3,hBe⟩ := decomp3_spec hB
  have hxB : x ∈ B.1 := by
    cases hb : B.1 with
    | nil => exact (hB1 hb).elim
    | cons b t =>
      rw [hb] at hBe
      have hb' : b = x := (List.cons.inj hBe).1
      simp [hb']
  have z11 := phi_zero_missing s A.1 B.1 x hxn.1 hxB
  have z21 := phi_zero_missing s A.2.1 B.1 x hxn.2 hxB
  have hab := second_letter_in_first_two hB1 hB2 hBe
  rcases hab with hab | hab
  · have z31 := phi_zero_missing s A.2.2 B.1 a han.2 hab
    simp [z11,z21,z31]
  · have z22 := phi_zero_missing s A.2.1 B.2.1 a han.1 hab
    simp [z11,z21,z22]
    ring

/-- Explicit boundary term: only leading currents on two proper subwords
appear. The endpoint dependence is linear through `kdot V [x]`. -/
def cubicBoundary (s : ℕ → ℕ → K) (x : ℕ) (A B : List ℕ) : K :=
  ((decomp2 A).map fun p => ((decomp2 B).map fun q =>
    kdot s p.2 [x] * (phi s p.1 q.1).1 * (phi s p.2 q.2).1).sum).sum

theorem cubic_endpoint_collapse (s : ℕ → ℕ → K) (a x : ℕ) (u v : List ℕ)
    (ha : a ∉ u) (hx : x ∉ a :: u) :
    cubPart s (phi s) ((a :: u) ++ [x]) (x :: a :: v) =
      cubicBoundary s x (a :: u) (a :: v) := by
  rw [cubic_endpoint_reduced s a x u v ha hx]
  have hxa : a ≠ x := by intro h; subst a; exact hx (by simp)
  have inner : ∀ A ∈ decomp3 ((a :: u) ++ [x]),
      ((decomp3 (x :: a :: v)).map fun B =>
        kdot s A.2.1 A.2.2 * (phi s A.1 B.2.1).1 *
          (phi s A.2.1 B.2.2).1 * (phi s A.2.2 B.1).1).sum =
      if A.2.2 = [x] then ((decomp2 (a :: v)).map fun q =>
        kdot s A.2.1 [x] * (phi s A.1 q.1).1 * (phi s A.2.1 q.2).1).sum else 0 := by
    intro A hA
    obtain ⟨hA1,hA2,hA3,hAe⟩ := decomp3_spec hA
    have han := head_split_exclusion (show a ∉ u ++ [x] by simp [ha,hxa]) hA1
      (show A.1 ++ (A.2.1 ++ A.2.2) = a :: (u ++ [x]) by
        simpa [List.append_assoc] using hAe)
    have ha3 : a ∉ A.2.2 := fun h => han (List.mem_append_right _ h)
    have point : ∀ B ∈ decomp3 (x :: a :: v),
        kdot s A.2.1 A.2.2 * (phi s A.1 B.2.1).1 *
          (phi s A.2.1 B.2.2).1 * (phi s A.2.2 B.1).1 =
        if A.2.2 = [x] then
          if B.1 = [x] then kdot s A.2.1 [x] * (phi s A.1 B.2.1).1 *
            (phi s A.2.1 B.2.2).1 else 0 else 0 := by
      intro B hB
      obtain ⟨hB1,hB2,hB3,hBe⟩ := decomp3_spec hB
      have hb := first_block_cases hB1
        (show B.1 ++ (B.2.1 ++ B.2.2) = x :: a :: v by
          simpa [List.append_assoc] using hBe)
      by_cases hs : B.1 = [x]
      · rw [hs,phi_single_right]
        by_cases hA : A.2.2 = [x] <;> simp [hA]
      · have hzero := phi_zero_missing s A.2.2 B.1 a ha3 (hb.resolve_left hs)
        simp [hzero,hs]
    rw [show ((decomp3 (x :: a :: v)).map fun B =>
        kdot s A.2.1 A.2.2 * (phi s A.1 B.2.1).1 *
          (phi s A.2.1 B.2.2).1 * (phi s A.2.2 B.1).1) =
      ((decomp3 (x :: a :: v)).map fun B => if A.2.2 = [x] then
          if B.1 = [x] then kdot s A.2.1 [x] * (phi s A.1 B.2.1).1 *
            (phi s A.2.1 B.2.2).1 else 0 else 0) from List.map_congr_left point]
    by_cases hs : A.2.2 = [x]
    · simp only [if_pos hs]
      exact sum_decomp3_first (K := K) (a :: v) x (by simp) (fun C D => kdot s A.2.1 [x] * (phi s A.1 C).1 * (phi s A.2.1 D).1)
    · simp [hs]
  rw [show ((decomp3 ((a :: u) ++ [x])).map fun A =>
      ((decomp3 (x :: a :: v)).map fun B => kdot s A.2.1 A.2.2 *
        (phi s A.1 B.2.1).1 * (phi s A.2.1 B.2.2).1 * (phi s A.2.2 B.1).1).sum) =
    ((decomp3 ((a :: u) ++ [x])).map fun A => if A.2.2 = [x] then
      ((decomp2 (a :: v)).map fun q => kdot s A.2.1 [x] *
        (phi s A.1 q.1).1 * (phi s A.2.1 q.2).1).sum else 0) from List.map_congr_left inner]
  exact sum_decomp3_last (K := K) (a :: u) x (by simp) (fun U V => ((decomp2 (a :: v)).map fun q => kdot s V [x] * (phi s U q.1).1 * (phi s V q.2).1).sum)

theorem numerator_correction_boundary (s : ℕ → ℕ → K) (a x : ℕ) (u v : List ℕ)
    (ha : a ∉ u) (hx : x ∉ a :: u) :
    (numer s ((a :: u) ++ [x]) (x :: a :: v)).2 =
      -(phi s (a :: u) (a :: v)).2 + cubicBoundary s x (a :: u) (a :: v) := by
  rw [numerator_correction_collapse s a x u v ha hx,
    cubic_endpoint_collapse s a x u v ha hx]

/-- The actual disk-integral orientation and normalization from component029. -/
theorem Z2_boundary (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β γ : List ℕ) (hβ : β ∈ columns n) :
    Z2 n s β γ = -(phi s (1 :: β) (1 :: γ)).2 +
      cubicBoundary s (n-1) (1 :: β) (1 :: γ) := by
  have hp : β.Perm (hardLabels n) := List.mem_permutations'.mp hβ
  apply numerator_correction_boundary
  · intro h
    have h' := List.mem_range'_1.mp (hp.mem_iff.mp h)
    omega
  · intro h
    rcases List.mem_cons.mp h with h | h
    · omega
    · have h' := List.mem_range'_1.mp (hp.mem_iff.mp h)
      omega

/-- Exact input for a future second-order KLT induction. This identity does
not assert that either sum is polynomial or physically regular. -/
theorem P2BG_boundary (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β δ : List ℕ) (hβ : β ∈ columns n) :
    P2BG n s β δ = ((columns n).map fun γ =>
      ((phi s (1 :: β) (1 :: γ)).2 - cubicBoundary s (n-1) (1 :: β) (1 :: γ)) *
        Srec s γ δ).sum := by
  unfold P2BG
  congr 1
  apply List.map_congr_left
  intro γ _
  rw [Z2_boundary s n hn β γ hβ]
  simp only [Smat]
  ring

end YMEYM.DiskCorrectionCollapse
