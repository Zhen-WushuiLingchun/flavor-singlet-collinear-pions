import YMEYM.Round8Supplement

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section
open scoped BigOperators

private abbrev Table := ℕ → ℕ → ℚ

private def diagWeight (M : ℚ) (T : Finset ℕ) (x y : ℕ) : ℚ :=
  if x ∈ T then (if y ∈ T then M*(M-1) else -(M-1))
  else if y ∈ T then -(M-1) else 2

private def slope (M : ℚ) (H T : Finset ℕ) (x y : ℕ) : ℚ :=
  if x ∈ H ∧ y ∈ H then diagWeight M T x y - (if y=x then diagWeight M T x x else 0) else 0

private theorem slope_symm (M : ℚ) (H T : Finset ℕ) (x y : ℕ) :
    slope M H T x y = slope M H T y x := by
  by_cases he : x=y
  · subst y; rfl
  · simp only [slope,he,Ne.symm he,ite_false,sub_zero,diagWeight]
    split_ifs <;> simp_all

private theorem partition_sum (S T : Finset ℕ) (u v : ℚ) :
    (∑ x ∈ S, if x ∈ T then u else v) = (S ∩ T).card * u + (S \ T).card * v := by
  rw [Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.filter_notMem_eq_sdiff]
  simp [nsmul_eq_mul]

private theorem row_on_set (M : ℚ) (H T S : Finset ℕ) (hs : S ⊆ H) (x : ℕ) (hx : x ∈ S) :
    ∑ y ∈ S, slope M H T x y =
      if x ∈ T then ((S ∩ T).card-1 : ℚ)*(M*(M-1)) - (S \ T).card*(M-1)
      else ((S \ T).card-1 : ℚ)*2 - (S ∩ T).card*(M-1) := by
  simp only [slope,hs hx,true_and]
  rw [Finset.sum_congr rfl (g := fun y => diagWeight M T x y -
       (if y=x then diagWeight M T x x else 0)) (fun y hy => by simp [hs hy])]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',ite_eq_left hx]
  by_cases h : x ∈ T <;> simp only [diagWeight,h,ite_true,ite_false,partition_sum] <;> ring

private def cut (s : Table) (S : Finset ℕ) : ℚ := ∑ x ∈ S, ∑ y ∈ S, s x y

private theorem cut_slope_ne (H T S : Finset ℕ) (ht : T ⊆ H) (htc : T.card=2)
    (hs : S ⊆ H) (hL : 2 ≤ S.card) (hR : S.card+2 ≤ H.card) :
    cut (slope ((H \ T).card : ℚ) H T) S ≠ 0 := by
  let a := (S ∩ T).card
  let b := (S \ T).card
  let m := (H \ T).card
  have hab : a+b=S.card := by
    dsimp [a,b]; rw [Nat.add_comm,Finset.card_sdiff_add_card_inter]
  have hm : m + 2 = H.card := by rw [← htc]; exact Finset.card_sdiff_add_card_eq_card ht
  have hat : a ≤ 2 := by rw [← htc]; exact Finset.card_le_card Finset.inter_subset_right
  have hform : cut (slope (m : ℚ) H T) S =
      (a : ℚ)*(((a : ℚ)-1)*(m*(m-1 : ℚ)) - b*(m-1 : ℚ)) +
      b*(((b : ℚ)-1)*2-a*(m-1 : ℚ)) := by
    unfold cut
    rw [Finset.sum_congr rfl (fun x hx => row_on_set (m : ℚ) H T S hs x hx),partition_sum]
  change cut (slope (m : ℚ) H T) S ≠ 0
  rw [hform]
  interval_cases a
  · have hb : (2 : ℚ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
    intro h; push_cast at h
    nlinarith only [h,mul_pos (by linarith : 0 < (b : ℚ)) (by linarith : 0 < (b : ℚ)-1)]
  · have h₁ : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
    have h₂ : (b : ℚ) < m := by exact_mod_cast (by omega : b < m)
    intro h; push_cast at h
    nlinarith only [h,mul_pos h₁ (sub_pos.mpr h₂)]
  · have h₂ : (b : ℚ) + 2 ≤ m := by exact_mod_cast (by omega : b + 2 ≤ m)
    intro h; push_cast at h
    nlinarith only [h,mul_pos (by linarith : 0 < (m : ℚ)-b) (by linarith : 0 < (m : ℚ)-b-1)]

private theorem slope_rows {n ℓ : ℕ} {T : Finset ℕ} (hℓ : ℓ ∈ Finset.Icc 1 n)
    (ht : T ⊆ (Finset.Icc 1 n).erase ℓ) (hc : T.card=2) (x : ℕ) (hx : x ∈ Finset.Icc 1 n) :
    let H := (Finset.Icc 1 n).erase ℓ
    ∑ y ∈ Finset.Icc 1 n, slope ((H \ T).card : ℚ) H T x y = 0 := by
  intro H
  by_cases he : x=ℓ
  · subst x; simp [slope,H]
  · have hxH : x ∈ H := Finset.mem_erase.mpr ⟨he,hx⟩
    rw [← Finset.sum_erase_add _ _ hℓ]
    change (∑ y ∈ H, slope _ H T x y) + slope _ H T x ℓ = 0
    rw [row_on_set _ H T H (Finset.Subset.refl _) x hxH,Finset.inter_eq_right.mpr ht,hc]
    have hlH : ℓ ∉ H := Finset.notMem_erase _ _
    simp only [slope,hlH,and_false,ite_false,add_zero]
    split_ifs <;> push_cast <;> ring

private def hardList (n ℓ : ℕ) := List.range' (ℓ+1) (n-ℓ) ++ List.range' 1 (ℓ-1)

private theorem hard_word {n ℓ : ℕ} (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ n) :
    (hardList n ℓ).Nodup ∧ (hardList n ℓ).toFinset = (Finset.Icc 1 n).erase ℓ := by
  constructor
  · rw [hardList,List.nodup_append']
    refine ⟨List.nodup_range',List.nodup_range',?_⟩
    intro x hx hy; rw [List.mem_range'_1] at hx hy; omega
  · ext x
    simp only [hardList,List.mem_toFinset,List.mem_append,List.mem_range'_1,Finset.mem_erase,Finset.mem_Icc]
    omega

private def onLine (s d : Table) (t : ℚ) (x y : ℕ) := s x y + t * d x y

private theorem cut_line (s d : Table) (t : ℚ) (S : Finset ℕ) :
    cut (onLine s d t) S = cut s S + t * cut d S := by
  simp only [cut,onLine,Finset.sum_add_distrib,Finset.mul_sum]

private theorem cut_list (s : Table) (X : List ℕ) (h : X.Nodup) :
    (X.map fun a => (X.map fun b => s a b).sum).sum = cut s X.toFinset := by
  simp only [cut,List.sum_toFinset _ h]

private def admissible (n ℓ : ℕ) (s : Table) : Prop :=
  (∀ a b, s a b = s b a) ∧ (∀ a, s a a = 0) ∧
  (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0) ∧ (∀ a, s ℓ a = 0)

private def coords {n : ℕ} (s : Table) (e : Edge n) := s (e.val.1.val+1) (e.val.2.val+1)

/-- On a soft face every cyclic hard cut can be avoided along one rational line. A
polynomial vanishing away from these cuts therefore vanishes at every rational table. -/
theorem dense_soft_table {n ℓ : ℕ} (hn : 6 ≤ n) (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ n) (A : Base n)
    (hgeneric : ∀ s : ℕ → ℕ → ℚ, (∀ a b, s a b = s b a) → (∀ a, s a a = 0) →
      (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0) → (∀ a, s ℓ a = 0) →
      (∀ (r : ℕ) (X : List ℕ), X <:+: (List.range' (ℓ+1) (n-ℓ) ++ List.range' 1 (ℓ-1)).rotate r →
        2 ≤ X.length → X.length + 3 ≤ n → (X.map fun a => (X.map fun b => s a b).sum).sum ≠ 0) →
      MvPolynomial.eval (fun e : Edge n => s (e.val.1.val+1) (e.val.2.val+1)) A = 0) :
    ∀ s : ℕ → ℕ → ℚ, (∀ a b, s a b = s b a) → (∀ a, s a a = 0) →
      (∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0) → (∀ a, s ℓ a = 0) →
      MvPolynomial.eval (fun e : Edge n => s (e.val.1.val+1) (e.val.2.val+1)) A = 0 := by
  classical
  intro s hsym hdiag hrow hsoft
  let H := (Finset.Icc 1 n).erase ℓ
  have he : ℓ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨h₁,h₂⟩
  have hcard : H.card=n-1 := by simp [H,Finset.card_erase_of_mem he,Nat.card_Icc]
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
  let T : Finset ℕ := {u,v}
  have ht : T ⊆ H := by
    intro x hx; simp [T] at hx; rcases hx with rfl | rfl <;> assumption
  have htc : T.card=2 := by simp [T,huv]
  let d := slope ((H \ T).card : ℚ) H T
  let sets := H.powerset.filter (fun S => 2 ≤ S.card ∧ S.card+2 ≤ H.card)
  let line : ℚ → Table := onLine s d
  have hline (t : ℚ) : admissible n ℓ (line t) := by
    refine ⟨fun a b => ?_,fun a => ?_,fun a ha hb => ?_,fun a => ?_⟩
    · simp only [line,onLine,hsym a b,d,slope_symm _ H T a b]
    · simp [line,onLine,hdiag,d,slope]
    · have hD : (∑ b ∈ Finset.Icc 1 n, d a b) = 0 :=
        slope_rows he ht htc a (Finset.mem_Icc.mpr ⟨ha,hb⟩)
      simp only [line,onLine,Finset.sum_add_distrib,← Finset.mul_sum,hrow a ha hb,hD,mul_zero,add_zero]
    · simp [line,onLine,hsoft,d,slope,H]
  let f : Finset ℕ → Polynomial ℚ := fun S => Polynomial.C (cut s S) + Polynomial.X * Polynomial.C (cut d S)
  have hf (S : Finset ℕ) (hs : S ∈ sets) : f S ≠ 0 := by
    obtain ⟨hSH,hl,hr⟩ := Finset.mem_filter.mp hs
    have hD := cut_slope_ne H T S ht htc (Finset.mem_powerset.mp hSH) hl hr
    intro h
    have := congrArg (fun p : Polynomial ℚ => p.coeff 1) h
    exact hD (by simpa [f] using this)
  let p : Polynomial ℚ := MvPolynomial.aeval (fun e : Edge n =>
    Polynomial.C (coords s e) + Polynomial.X * Polynomial.C (coords d e)) A
  have hval (t : ℚ) : p.eval t = MvPolynomial.eval (coords (line t)) A := by
    change (Polynomial.aeval t) (MvPolynomial.aeval _ A) = _
    rw [MvPolynomial.comp_aeval_apply]
    rw [MvPolynomial.aeval_eq_eval]
    apply congrArg (fun z : Edge n → ℚ => MvPolynomial.eval z A)
    funext e
    change (Polynomial.aeval t) (Polynomial.C _ + Polynomial.X * Polynomial.C _) = _
    rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C]
    rfl
  by_contra hnz
  have hp : p ≠ 0 := by
    intro hz
    have h := hval 0
    rw [hz,Polynomial.eval_zero] at h
    have heq : line 0 = s := by funext a b; simp [line,onLine]
    rw [heq] at h
    exact hnz h.symm
  have hprod : (p * ∏ S ∈ sets, f S) ≠ 0 := mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr hf)
  obtain ⟨t,ht'⟩ : ∃ t : ℚ, (p * ∏ S ∈ sets, f S).eval t ≠ 0 := by
    by_contra! h
    exact hprod (Polynomial.funext (fun t => by simpa using h t))
  rw [Polynomial.eval_mul,Polynomial.eval_prod] at ht'
  obtain ⟨hpt,hct⟩ := mul_ne_zero_iff.mp ht'
  obtain ⟨hs₁,hs₂,hs₃,hs₄⟩ := hline t
  apply hpt
  rw [hval]
  apply hgeneric _ hs₁ hs₂ hs₃ hs₄
  intro r X hx hx₂ hx₃
  obtain ⟨hnd,hset⟩ := hard_word h₁ h₂
  have hi : X.Sublist ((hardList n ℓ).rotate r) := hx.sublist
  have hdX := hi.nodup ((List.nodup_rotate).mpr hnd)
  have hsX : X.toFinset ⊆ H := by
    intro x hx'
    change x ∈ (Finset.Icc 1 n).erase ℓ
    rw [← hset,List.mem_toFinset]
    exact List.mem_rotate.mp (hi.subset (List.mem_toFinset.mp hx'))
  have hmem : X.toFinset ∈ sets := by
    apply Finset.mem_filter.mpr
    rw [List.toFinset_card_of_nodup hdX]
    exact ⟨Finset.mem_powerset.mpr hsX,hx₂,by omega⟩
  have h := Finset.prod_ne_zero_iff.mp hct X.toFinset hmem
  rw [cut_list _ _ hdX]
  change (f X.toFinset).eval t ≠ 0 at h
  change (Polynomial.C _ + Polynomial.X * Polynomial.C _).eval t ≠ 0 at h
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_C] at h
  exact (cut_line s d t X.toFinset).symm ▸ h

end
end PionProjection.Contact
