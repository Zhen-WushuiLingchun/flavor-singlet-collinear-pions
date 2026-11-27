import YMEYM.Round8Supplement
import YMEYM.Round8PointChart

set_option autoImplicit false
namespace PionProjection.Contact
noncomputable section
open YMEYM YMEYM.TensorGenerators275
open scoped BigOperators

/- A symmetric zero-row-sum perturbation whose every off-diagonal entry on the
   physical labels is nonzero. The two parts have sizes 2 and n-2. -/
private def rawDir (n a b : ℕ) : ℚ :=
  if a ≤ 2 then
    if b ≤ 2 then (n-2 : ℚ) * (n-3 : ℚ) else -(n-3 : ℚ)
  else if b ≤ 2 then -(n-3 : ℚ) else 2

private def dir (n a b : ℕ) : ℚ := rawDir n a b - if b = a then rawDir n a a else 0

private theorem dir_symm (n a b : ℕ) : dir n a b = dir n b a := by
  by_cases hab : a = b
  · subst b; rfl
  · simp [dir, rawDir,hab,Ne.symm hab]
    split_ifs <;> rfl

private theorem dir_diag (n a : ℕ) : dir n a a = 0 := by simp [dir]

private theorem dir_ne {n a b : ℕ} (hn : 4 ≤ n) (hab : a ≠ b) : dir n a b ≠ 0 := by
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h₂ : (n : ℚ) - 2 ≠ 0 := by linarith
  have h₃ : (n : ℚ) - 3 ≠ 0 := by linarith
  simp only [dir,Ne.symm hab,ite_false,sub_zero,rawDir]
  split_ifs <;> simp [h₂,h₃] <;> linarith

private theorem sum_parts {n : ℕ} (hn : 4 ≤ n) (A B : ℚ) :
    (∑ b ∈ Finset.Icc 1 n, (if b ≤ 2 then A else B)) = 2*A + (n-2 : ℚ)*B := by
  classical
  have low : (Finset.Icc 1 n).filter (· ≤ 2) = Finset.Icc 1 2 := by
    ext b; simp only [Finset.mem_filter,Finset.mem_Icc]; omega
  have high : (Finset.Icc 1 n).filter (fun b => ¬ b ≤ 2) = Finset.Icc 3 n := by
    ext b; simp only [Finset.mem_filter,Finset.mem_Icc]; omega
  rw [Finset.sum_ite,low,high]
  simp only [Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]
  have hcard : n + 1 - 3 = n - 2 := by omega
  rw [hcard,Nat.cast_sub (by omega : 2 ≤ n)]
  norm_num

private theorem dir_sum {n a : ℕ} (hn : 4 ≤ n) (ha : a ∈ Finset.Icc 1 n) :
    (∑ b ∈ Finset.Icc 1 n, dir n a b) = 0 := by
  classical
  simp only [dir,Finset.sum_sub_distrib,Finset.sum_ite_eq',ha,ite_true]
  by_cases h : a ≤ 2
  · simp only [rawDir,h,ite_true,sum_parts hn]; ring
  · simp only [rawDir,h,ite_false,sum_parts hn]; ring

private theorem last_from_rows {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (f g : ℕ → K)
    (hf : (∑ i ∈ Finset.Icc 1 n, f i) = 0) (hg : (∑ i ∈ Finset.Icc 1 n, g i) = 0)
    (h : ∀ i, 1 ≤ i → i < n → f i = g i) {b : ℕ} (hb₁ : 1 ≤ b) (hb₂ : b ≤ n) : f b = g b := by
  by_cases he : b = n
  · subst b
    have hset : Finset.Icc 1 n = insert n (Finset.Icc 1 (n-1)) := by
      ext r; simp only [Finset.mem_insert,Finset.mem_Icc]; omega
    have hnot : n ∉ Finset.Icc 1 (n-1) := by simp; omega
    have hsum : (∑ i ∈ Finset.Icc 1 (n-1), f i) = ∑ i ∈ Finset.Icc 1 (n-1), g i :=
      Finset.sum_congr rfl fun i hi => h i (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)
    rw [hset,Finset.sum_insert hnot,hsum] at hf
    rw [hset,Finset.sum_insert hnot] at hg
    exact add_right_cancel (hf.trans hg.symm)
  · exact h b hb₁ (by omega)

theorem path_mom {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    mom (chartLeg K n) (List.range' 1 n) = 0 := by
  apply chartLeg_sum_word_zero _ _ List.nodup_range'
  · intro d; have := d.isLt; simp only [List.mem_range'_1]; omega
  · simp only [List.mem_range'_1]; omega

theorem realize_pair {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 4 ≤ n)
    (s : ℕ → ℕ → K) (hs : ∀ a b, s a b = s b a)
    (hr : ∀ a, 1 ≤ a → a ≤ n → (∑ b ∈ Finset.Icc 1 n, s a b) = 0) :
    let G : Matrix (Axis n) (Axis n) K := fun i j => s (i.val+1) (j.val+1) / 2
    ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n →
      2 * dot G (chartLeg K n a) (chartLeg K n b) = s a b := by
  intro G
  let v := chartLeg K n
  let f := fun a b => 2 * dot G (v a) (v b)
  have hG : G.IsSymm := by ext i j; exact congrArg (· / 2) (hs _ _)
  have hfs (i j : ℕ) : f i j = f j i := by simp only [f,dot_comm hG (v i) (v j)]
  have hsum : (∑ b ∈ Finset.Icc 1 n, v b) = 0 := by
    have hword : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
      ext i; simp only [List.mem_toFinset,List.mem_range'_1,Finset.mem_Icc]; omega
    rw [← hword,List.sum_toFinset _ List.nodup_range']
    exact path_mom hn
  have hfr (i : ℕ) : ∑ b ∈ Finset.Icc 1 n, f i b = 0 := by
    simp only [f,dot_eq_bilin,← Finset.mul_sum,← map_sum,hsum,map_zero,mul_zero]
  have axis_pair (a b : ℕ) (ha₁ : 1 ≤ a) (ha₂ : a < n) (hb₁ : 1 ≤ b) (hb₂ : b < n) :
      f a b = s a b := by
    let i : Axis n := ⟨a-1,by omega⟩
    let j : Axis n := ⟨b-1,by omega⟩
    have hi : i.val+1=a := by dsimp [i]; omega
    have hj : j.val+1=b := by dsimp [j]; omega
    change 2 * dot G (chartLeg K n a) (chartLeg K n b) = _
    rw [← hi,← hj,chartLeg_axis,chartLeg_axis,dot_eq_bilin,Matrix.toBilin'_single]
    dsimp [G]; rw [hs]; ring
  have first (a b : ℕ) (ha : 1 ≤ a) (ha' : a < n) (hb : 1 ≤ b) (hb' : b ≤ n) :
      f a b = s a b :=
    last_from_rows hn (f a) (s a) (hfr a) (hr a ha ha'.le) (axis_pair a · ha ha' · ·) hb hb'
  intro a b ha ha' hb hb'
  change f a b = s a b
  apply last_from_rows hn (f a) (s a) (hfr a) (hr a ha ha') _ hb hb'
  intro t ht htn
  rw [hfs a t,hs a t]
  exact first t a ht htn ha ha'

theorem softPathExists : SoftPathExistsContract := by
  classical
  intro n ℓ s hn hℓ hnℓ hs hd hr hsoft hhard
  let R := Polynomial ℚ
  let K := FractionRing R
  let inc : R →+* K := algebraMap R K
  let eps : K := inc Polynomial.X
  let ev := Polynomial.evalRingHom (0 : ℚ)
  let S (a b : ℕ) : R := Polynomial.C (s a b) + Polynomial.X * Polynomial.C (dir n a b)
  let T (a b : ℕ) : K := inc (S a b)
  let G : Matrix (Axis n) (Axis n) K := fun i j => T (i.val+1) (j.val+1) / 2
  let k := chartLeg K n
  let kh := eps⁻¹ • k ℓ
  let pre := List.range' 1 (ℓ-1)
  let post := List.range' (ℓ+1) (n-ℓ)
  have hcat : pre ++ ℓ :: post = List.range' 1 n := by
    dsimp only [pre,post]
    have he : 1 + (ℓ-1) = ℓ := by omega
    have hjoin := List.range'_append_1 (s := 1) (m := ℓ-1) (n := n-(ℓ-1))
    rw [he] at hjoin
    have hlen : n - (ℓ-1) = (n-ℓ)+1 := by omega
    rw [hlen,List.range'_succ] at hjoin
    simpa [List.append_assoc,show ℓ-1+(n-ℓ+1)=n by omega] using hjoin
  have legs {a : ℕ} (ha : a ∈ pre ++ post) : 1 ≤ a ∧ a ≤ n ∧ a ≠ ℓ := by
    rcases List.mem_append.mp ha with ha | ha
    · change a ∈ List.range' 1 (ℓ-1) at ha
      simp only [List.mem_range'_1] at ha
      omega
    · change a ∈ List.range' (ℓ+1) (n-ℓ) at ha
      simp only [List.mem_range'_1] at ha
      omega
  have hne : eps ≠ 0 :=
    (map_ne_zero_iff inc (IsFractionRing.injective R K)).mpr Polynomial.X_ne_zero
  have ts (a b : ℕ) : T a b = T b a := by
    simp only [T,S,hs a b,dir_symm n a b]
  have td (a : ℕ) : T a a = 0 := by simp [T,S,hd,dir_diag]
  have tr (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n) : (∑ b ∈ Finset.Icc 1 n, T a b) = 0 := by
    simp only [T,S,← map_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      hr a ha han,dir_sum hn (Finset.mem_Icc.mpr ⟨ha,han⟩),map_zero,mul_zero,add_zero]
  have pair {a b : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (hb : 1 ≤ b) (hbn : b ≤ n) :
      2 * dot G (k a) (k b) = T a b := realize_pair hn T ts tr a b ha han hb hbn
  refine ⟨G,k,kh,dir n ℓ,hcat ▸ List.Perm.refl _,?_,?_,?_,path_mom hn,?_,?_,?_,hhard,?_⟩
  · simp
  · ext i j; exact congrArg (· / 2) (ts _ _)
  · intro a ha han
    have hp := pair ha han ha han
    rw [td] at hp
    exact (mul_eq_zero.mp hp).resolve_left (by norm_num)
  · change k ℓ = eps • eps⁻¹ • k ℓ
    rw [smul_smul,mul_inv_cancel₀ hne,one_smul]
  · intro a ha b hb
    obtain ⟨ha₁,ha₂,-⟩ := legs ha
    obtain ⟨hb₁,hb₂,-⟩ := legs hb
    rw [pair ha₁ ha₂ hb₁ hb₂]
    have hval : ev (S a b) = s a b := by
      change Polynomial.eval 0 (Polynomial.C (s a b) + Polynomial.X * Polynomial.C (dir n a b)) = _
      rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,zero_mul,add_zero]
    rw [← hval]
    exact regularAt_of_base (ev := ev) (S a b)
  · intro a ha
    obtain ⟨ha₁,ha₂,-⟩ := legs ha
    have hp := pair hℓ hnℓ ha₁ ha₂
    have hentry : T ℓ a = eps * inc (Polynomial.C (dir n ℓ a)) := by
      change inc (Polynomial.C (s ℓ a) + Polynomial.X * Polynomial.C (dir n ℓ a)) = _
      rw [hsoft a,map_zero,zero_add,map_mul]
    rw [hentry] at hp
    have hprod : 2 * dot G kh (k a) = inc (Polynomial.C (dir n ℓ a)) := by
      dsimp only [kh]
      rw [dot_smul_left,mul_left_comm, hp,← mul_assoc,inv_mul_cancel₀ hne,one_mul]
    rw [hprod]
    simpa [ev] using regularAt_of_base (ev := ev) (Polynomial.C (dir n ℓ a))
  · intro a ha
    have hmem : a ∈ post ++ pre := ha.elim List.mem_of_head? List.mem_of_getLast?
    have hhardmem : a ∈ pre ++ post := by simpa only [List.mem_append,or_comm] using hmem
    exact dir_ne hn (legs hhardmem).2.2.symm

#print axioms softPathExists

end
end PionProjection.Contact
