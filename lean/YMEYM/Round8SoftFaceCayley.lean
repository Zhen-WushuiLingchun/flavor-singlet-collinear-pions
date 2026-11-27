import YMEYM.Round8SoftPath
import YMEYM.Round8SoftGeometry
import YMEYM.Round8CutChart
import YMEYM.CayleyReroot
import YMEYM.CayleySingleSoft

/-! The Cayley Adler value on the regular locus of the soft face. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PionProjection.Contact
noncomputable section

open YMEYM Matrix TensorGenerators275 TensorSpecialization281
open scoped BigOperators

theorem softWord_eq_range {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    List.range' 1 (ℓ - 1) ++ ℓ :: List.range' (ℓ + 1) (n - ℓ) = List.range' 1 n := by
  have he : 1 + (ℓ - 1) = ℓ := by omega
  have hj := List.range'_append_1 (s := 1) (m := ℓ - 1) (n := n - (ℓ - 1))
  rw [he, show n - (ℓ - 1) = (n - ℓ) + 1 by omega, List.range'_succ] at hj
  simpa [List.append_assoc, show ℓ - 1 + (n - ℓ + 1) = n by omega] using hj

private theorem cayley_turn_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (W : List ℕ)
    (heven : W.length % 2 = 0) (hc : (W.map k).sum = 0) :
    CayleyTrees.amplitude B ((W.rotate 1).map k) = CayleyTrees.amplitude B (W.map k) := by
  cases W with
  | nil => rfl
  | cons a v =>
    induction v using List.reverseRecOn with
    | nil => simp at heven
    | append_singleton w z _ =>
      have hw : (w.map k).length % 2 = 0 := by
        simp only [List.length_cons, List.length_append, List.length_nil] at heven
        simp only [List.length_map]
        omega
      have hsum : k a + (w.map k).sum + k z = 0 := by simpa [add_assoc] using hc
      have hz : k z = -(k a + (w.map k).sum) := eq_neg_of_add_eq_zero_right hsum
      rw [List.rotate_cons_succ, List.rotate_zero]
      change CayleyTrees.amplitude B (((w ++ [z]) ++ [a]).map k) =
        CayleyTrees.amplitude B (((a :: w) ++ [z]).map k)
      simp only [CayleyTrees.amplitude, List.dropLast_concat,
        List.map_append, List.map_cons, List.map_nil]
      rw [hz]
      exact (CayleyReroot.numer_reroot B (k a) (w.map k) hw).symm

private theorem cayley_rotate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ → V) (W : List ℕ)
    (heven : W.length % 2 = 0) (hc : (W.map k).sum = 0) (r : ℕ) :
    CayleyTrees.amplitude B ((W.rotate r).map k) = CayleyTrees.amplitude B (W.map k) := by
  induction r with
  | zero => rw [List.rotate_zero]
  | succ r ih =>
    have h := cayley_turn_one B k (W.rotate r) (by simpa only [List.length_rotate] using heven)
      (((List.rotate_perm W r).map k).sum_eq.trans hc)
    rw [List.rotate_rotate] at h
    exact h.trans ih

private theorem chartLeg_outside {K : Type*} [Field K] {n r : ℕ} (hn : 4 ≤ n)
    (hr : ¬(1 ≤ r ∧ r ≤ n)) : chartLeg K n r = 0 := by
  funext d
  have h := d.isLt
  have h1 : r ≠ n := by omega
  have h2 : r ≠ d.val + 1 := by omega
  simp [chartLeg, h1, h2]

private theorem dot_sum_right {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (a : σ → K) (W : List ℕ) :
    dot G a (mom k W) = (W.map fun x => dot G a (k x)).sum := by
  induction W with
  | nil => simp [mom_nil, dot_zero_right]
  | cons b W ih => rw [mom_cons, dot_add_right, ih]; rfl

private theorem dot_sum_left {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (a : σ → K) (W : List ℕ) :
    dot G (mom k W) a = (W.map fun x => dot G (k x) a).sum := by
  induction W with
  | nil => simp [mom_nil, dot_zero_left]
  | cons b W ih => rw [mom_cons, dot_add_left, ih]; rfl

private theorem double_mass_of_table {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (k : ℕ → σ → K) (s : ℕ → ℕ → K) (W : List ℕ)
    (h : ∀ a ∈ W, ∀ b ∈ W, 2 * dot G (k a) (k b) = s a b) :
    2 * dot G (mom k W) (mom k W) = (W.map fun a => (W.map fun b => s a b).sum).sum := by
  rw [dot_sum_left, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [dot_sum_right, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun b hb => h a ha b hb)

private theorem mom_filter_soft {K σ : Type*} [Field K] (k : ℕ → σ → K) {ℓ : ℕ}
    (h : k ℓ = 0) (W : List ℕ) : mom k (W.filter (fun a => a != ℓ)) = mom k W := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    by_cases ha : a = ℓ
    · subst a; simp [mom_cons, h, ih]
    · have hh : (a != ℓ) = true := by simp [ha]
      simp [hh, mom_cons, ih]

private theorem filter_soft_length (W : List ℕ) (ℓ : ℕ) (hW : W.Nodup) :
    W.length ≤ (W.filter (fun a => a != ℓ)).length + 1 := by
  induction W with
  | nil => simp
  | cons a W ih =>
    obtain ⟨hNo, hN⟩ := List.nodup_cons.mp hW
    by_cases ha : a = ℓ
    · subst a
      have he : W.filter (fun a => a != ℓ) = W := by
        apply List.filter_eq_self.mpr
        intro a ha
        have hh : a ≠ ℓ := fun h => hNo (h ▸ ha)
        simp [hh]
      simp [he]
    · have hh : (a != ℓ) = true := by simp [ha]
      have h := ih hN
      simp only [List.filter_cons, hh, ite_true, List.length_cons]
      omega

theorem cayley_soft_face {n ℓ : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0)
    (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (s : ℕ → ℕ → ℚ)
    (hS : ∀ a b, s a b = s b a) (hD : ∀ a, s a a = 0)
    (hRows : ∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0) (hSoft : ∀ a, s ℓ a = 0)
    (hHard : ∀ (r : ℕ) (X : List ℕ), X <:+: (List.range' (ℓ + 1) (n - ℓ) ++ List.range' 1 (ℓ - 1)).rotate r →
      2 ≤ X.length → X.length + 3 ≤ n → (X.map fun a => (X.map fun b => s a b).sum).sum ≠ 0) :
    RegularAt (MvPolynomial.eval (fun e : Edge n => s (e.val.1.val + 1) (e.val.2.val + 1)))
      (genericPions n (List.range' 1 n)) 0 := by
  let ev := MvPolynomial.eval (fun e : Edge n => s (e.val.1.val + 1) (e.val.2.val + 1))
  let G : Matrix (Axis n) (Axis n) ℚ := fun a b => s (a.val + 1) (b.val + 1) / 2
  let Q := chartLeg ℚ n
  let x := Function.update Q ℓ 0
  have hG : G.IsSymm := by ext a b; exact congrArg (· / 2) (hS _ _)
  have hPair (a b : ℕ) (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) :
      2 * dot G (Q a) (Q b) = s a b := realize_pair hn s hS hRows a b ha.1 ha.2 hb.1 hb.2
  have hNull (a : ℕ) (ha : 1 ≤ a ∧ a ≤ n) : dot G (Q a) (Q a) = 0 :=
    (mul_eq_zero.mp ((hPair a a ha ha).trans (hD a))).resolve_left two_ne_zero
  have hGr : mappedGram ev = G := by
    have hev : ev = MvPolynomial.eval₂Hom (algebraMap ℚ ℚ) (fun e : Edge n => 2 * G e.val.1 e.val.2) := by
      unfold ev MvPolynomial.eval
      rw [show algebraMap ℚ ℚ = RingHom.id ℚ from rfl]
      congr 1
      funext e
      dsimp [G]
      ring
    rw [hev]
    apply mappedGram_eq hn G hG
    · intro a; simp [G, hD]
    · have h := hNull n ⟨by omega, le_rfl⟩
      have hQ : Q n = fun _ => -1 := by funext a; simp [Q, chartLeg]
      rw [hQ, dot_eq_bilin, Matrix.toBilin'_apply] at h
      simpa using h
  have hRad (r : ℕ) : dot G (Q ℓ) (Q r) = 0 := by
    by_cases h : 1 ≤ r ∧ r ≤ n
    · exact (mul_eq_zero.mp ((hPair ℓ r ⟨hℓ, hℓn⟩ h).trans (hSoft r))).resolve_left two_ne_zero
    · rw [show Q r = 0 from chartLeg_outside hn h, dot_zero_right]
  have hxPair (a b : ℕ) : dot G (x a) (x b) = dot G (Q a) (Q b) := by
    by_cases ha : a = ℓ
    · subst a; simp [x, dot_zero_left, hRad]
    · by_cases hb : b = ℓ
      · subst b; simp [x, Function.update_of_ne ha, dot_zero_right, dot_comm hG (Q a) (Q ℓ), hRad]
      · simp [x, Function.update_of_ne ha, Function.update_of_ne hb]
  have hU0 : x ℓ = 0 := Function.update_self _ _ _
  have hXPair (a b : ℕ) (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) :
      2 * dot G (x a) (x b) = s a b := by rw [hxPair, hPair a b ha hb]
  let pre := List.range' 1 (ℓ - 1)
  let post := List.range' (ℓ + 1) (n - ℓ)
  let H := post ++ pre
  let W := ℓ :: H
  have hrot : List.range' 1 n ~r W := by rw [← softWord_eq_range hℓ hℓn]; exact soft_rotation pre post ℓ
  obtain ⟨r, hr⟩ := hrot
  have hWp : W.Perm (List.range' 1 n) := hr ▸ List.rotate_perm _ _
  have hWL := Residues.word_length hWp
  have hWN := Residues.word_nodup hWp
  have hWO : W.dropLast.length % 2 = 1 := by simp only [List.length_dropLast, hWL]; omega
  have hWq : mom Q W = 0 := (hWp.map Q).sum_eq.trans (path_mom hn)
  have hReg {X : List ℕ} (hX : X <:+: W.dropLast) (hXOdd : X.length % 2 = 1)
      (hXmin : 3 ≤ X.length) (hXmax : X.length < W.dropLast.length) :
      CayleyTrees.prop (Matrix.toBilin' G) (X.map x) ≠ 0 := by
    let V := X.filter (fun a => a != ℓ)
    have hXW := hX.trans (show W.dropLast <:+: W from (List.dropLast_prefix W).isInfix)
    have hXV : V.length ≤ X.length := List.length_filter_le _ _
    have hLen : X.length ≤ V.length + 1 := filter_soft_length X ℓ (hXW.sublist.nodup hWN)
    have hReg : ∃ r', V <:+: H.rotate r' := by
      simpa only [List.append_nil] using hard_infix_of_soft_infix (pre := []) (post := H) (ℓ := ℓ) (r := 0)
        (show ([] ++ ℓ :: H).Nodup from hWN) (by simpa only [List.nil_append, List.rotate_zero] using hXW)
    obtain ⟨r', hr'⟩ := hReg
    have hV3 : V.length + 3 ≤ n := by simp only [List.length_dropLast, hWL] at hXmax hWO; omega
    have hmass := hHard r' V (by exact hr') (by omega) hV3
    have hPairV (a : ℕ) (ha : a ∈ V) (b : ℕ) (hb : b ∈ V) : 2 * dot G (x a) (x b) = s a b :=
      hXPair a b (Residues.word_range hWp a (hXW.sublist.subset (List.mem_filter.mp ha).1))
        (Residues.word_range hWp b (hXW.sublist.subset (List.mem_filter.mp hb).1))
    rw [← double_mass_of_table G x s V hPairV, show mom x V = mom x X from mom_filter_soft x hU0 X] at hmass
    rw [Residues.prop_dot]
    exact fun h => hmass (by simp [h])
  have hWamp : CayleyTrees.amplitude (Matrix.toBilin' G) (W.map x) = 0 := by
    have hH : H ≠ [] := by intro h; change (ℓ :: H).length = n at hWL; rw [h] at hWL; simp at hWL; omega
    obtain ⟨Z, b, hHb⟩ : ∃ Z b, H = Z ++ [b] :=
      ⟨H.dropLast, H.getLast hH, (List.dropLast_concat_getLast hH).symm⟩
    have hWs : W = (ℓ :: Z) ++ [b] := by simp [W, hHb]
    have hWdrop : W.dropLast = ℓ :: Z := by rw [hWs, List.dropLast_concat]
    have hVlive (a : ℕ) (ha : a ∈ ℓ :: Z) : 1 ≤ a ∧ a ≤ n :=
      Residues.word_range hWp a (hWs.symm ▸ List.mem_append_left _ ha)
    have hb : 1 ≤ b ∧ b ≤ n := Residues.word_range hWp b (by simp [hWs])
    have hC : mom Q (ℓ :: Z) + Q b = 0 := by rw [hWs, mom_append, mom_singleton] at hWq; exact hWq
    have hNormQ : dot G (mom Q (ℓ :: Z)) (mom Q (ℓ :: Z)) = 0 := by
      rw [eq_neg_of_add_eq_zero_left hC, dot_neg_left, dot_neg_right, neg_neg, hNull b hb]
    have hNorm : dot G (mom x (ℓ :: Z)) (mom x (ℓ :: Z)) = 0 := by
      apply mul_left_cancel₀ (a := (2 : ℚ)) two_ne_zero
      rw [double_mass_of_table G x s _ (fun a ha b hb => hXPair a b (hVlive a ha) (hVlive b hb)),
        ← double_mass_of_table G Q s _ (fun a ha b hb => hPair a b (hVlive a ha) (hVlive b hb)), hNormQ]
    have hMaps : W.map x = 0 :: (Z.map x ++ [x b]) := by simp [hWs, hU0]
    rw [hMaps]
    apply CayleySingleSoft.amplitude_soft_zero (B := Matrix.toBilin' G) [] (Z.map x) (x b)
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (by simpa using hv)
      rw [← dot_eq_bilin, hxPair]
      exact hNull a (hVlive a (by simp [ha]))
    · intro U hU hO h3 hmax
      have he : (ℓ :: Z).map x = 0 :: Z.map x := by simp [hU0]
      obtain ⟨X, hX, rfl⟩ := List.infix_map_iff.mp (show U <:+: (ℓ :: Z).map x by simpa only [he, List.nil_append] using hU)
      have hZ : (Z.map x).length = Z.length := List.length_map _
      have hLm : X.length < W.dropLast.length := by simpa [hWdrop, hZ] using hmax
      exact hReg (hWdrop.symm ▸ hX) (by simpa only [List.length_map] using hO)
        (by simpa only [List.length_map] using h3) hLm
    · simpa [hWdrop] using hWO
    · have hM : (ℓ :: Z).map x = [] ++ 0 :: Z.map x := by simp [hU0]
      rw [← hM, Residues.prop_dot]
      exact hNorm
  have hRg : (ringAt ev).RelM (PionProjection.gram n) G := by
    intro a b
    apply (ringAt_iff ev).mpr
    rw [← hGr]
    exact Residues.regular_gram_entry ev a b
  have hmom (a : ℕ) : (ringAt ev).RelV (q n a) (Q a) := fun b =>
    (ringAt_iff ev).mpr (Residues.regular_chartLeg ev a b)
  have hPairReg (a b : ℕ) : RegularAt ev (Matrix.toBilin' (PionProjection.gram n) (q n a) (q n b))
      (Matrix.toBilin' G (x a) (x b)) := by
    rw [← dot_eq_bilin, ← dot_eq_bilin, hxPair]
    exact (ringAt_iff ev).mp (rel_dot hRg (hmom a) (hmom b))
  have hFinal := cayleyNumer_regular ev (Matrix.toBilin' (PionProjection.gram n)) (Matrix.toBilin' G)
    (q n) x hPairReg W.dropLast (fun X hX hMin hMax hOdd => hReg hX hOdd hMin (by omega))
  have hFinal' : RegularAt ev (genericPions n W) (CayleyTrees.amplitude (Matrix.toBilin' G) (W.map x)) :=
    by simpa only [genericPions, CayleyTrees.amplitude, ← List.map_dropLast] using hFinal
  have hR : genericPions n W = genericPions n (List.range' 1 n) := by
    rw [← hr]
    exact cayley_rotate _ (q n) (List.range' 1 n) (by simpa using he) (path_mom hn) r
  rwa [hR, hWamp] at hFinal'

end
end PionProjection.Contact
