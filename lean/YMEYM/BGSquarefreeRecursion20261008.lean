import YMEYM.BGProperIntervalProduct20261008
import YMEYM.BGIntervalLocality172

/-! Literal BG recursion cleared by distinct first-word interval factors.
The proof works uniformly for parameter families in a polynomial-function subring,
so its polynomial numerator is a single expression valid at every regular point.
No property of the second word, and no nonzero amputated root mass, is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace YMEYM.BGSquarefreeRecursion20261008
open DiskPeriodBG BGProperIntervalProduct20261008
noncomputable section
variable {X K : Type*} [Field K]

def massFamily (s : X → ℕ → ℕ → K) (w : List ℕ) : X → K := fun x => sA (s x) w

def current0 (s : X → ℕ → ℕ → K) (A B : List ℕ) : X → K := fun x => (phi (s x) A B).1

def current2 (s : X → ℕ → ℕ → K) (A B : List ℕ) : X → K := fun x => (phi (s x) A B).2

theorem family_sum_mem {ι : Type*} (Rg : Subring (X → K)) (l : List ι)
    (f : X → ι → K) (h : ∀ i ∈ l, (fun x => f x i) ∈ Rg) :
    (fun x => (l.map (f x)).sum) ∈ Rg := by
  induction l with
  | nil => change (0 : X → K) ∈ Rg; exact Rg.zero_mem
  | cons a l ih =>
    change (fun x => f x a + (l.map (f x)).sum) ∈ Rg
    exact Rg.add_mem (h a (List.mem_cons_self ..))
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem family_sum_scaled_mem {ι : Type*} (Rg : Subring (X → K)) (l : List ι)
    (f : X → ι → K) (d : X → K)
    (h : ∀ i ∈ l, (fun x => f x i * d x) ∈ Rg) :
    (fun x => (l.map (f x)).sum * d x) ∈ Rg := by
  have he : (fun x => (l.map (f x)).sum * d x) =
      (fun x => (l.map (fun i => f x i * d x)).sum) := by
    funext x; exact (List.sum_map_mul_right l (f x) (d x)).symm
  rw [he]
  exact family_sum_mem Rg l _ h

theorem family_add_scaled_mem (Rg : Subring (X → K)) (f g d : X → K)
    (hf : (fun x => f x * d x) ∈ Rg) (hg : (fun x => g x * d x) ∈ Rg) :
    (fun x => (f x + g x) * d x) ∈ Rg := by
  have h := Rg.add_mem hf hg
  convert h using 1
  funext x
  simp only [Pi.add_apply]
  exact add_mul _ _ _

theorem family_sub_scaled_mem (Rg : Subring (X → K)) (f g d : X → K)
    (hf : (fun x => f x * d x) ∈ Rg) (hg : (fun x => g x * d x) ∈ Rg) :
    (fun x => (f x - g x) * d x) ∈ Rg := by
  have h := Rg.sub_mem hf hg
  convert h using 1
  funext x
  simp only [Pi.sub_apply]
  exact sub_mul _ _ _

theorem family_prefactor_scaled_mem (Rg : Subring (X → K)) (f g d : X → K)
    (hf : f ∈ Rg) (hg : (fun x => g x * d x) ∈ Rg) :
    (fun x => (f x * g x) * d x) ∈ Rg := by
  have h := Rg.mul_mem hf hg
  convert h using 1
  funext x
  simp only [Pi.mul_apply]
  exact mul_assoc _ _ _

theorem massFamily_mem (Rg : Subring (X → K)) (s : X → ℕ → ℕ → K)
    (hs : ∀ i j, (fun x => s x i j) ∈ Rg) (w : List ℕ) : massFamily s w ∈ Rg := by
  induction w with
  | nil => exact Rg.zero_mem
  | cons a t ih =>
    change (fun x => (t.map (fun b => sp (s x) a b)).sum + sA (s x) t) ∈ Rg
    apply Rg.add_mem _ ih
    apply family_sum_mem Rg t
    intro b _
    by_cases h : a ≤ b
    · simpa only [sp, ite_eq_left h] using hs a b
    · simpa only [sp, ite_eq_right h] using hs b a

theorem kdotFamily_mem (Rg : Subring (X → K)) (s : X → ℕ → ℕ → K)
    (hs : ∀ i j, (fun x => s x i j) ∈ Rg) (A B : List ℕ) :
    (fun x => kdot (s x) A B) ∈ Rg := by
  unfold kdot
  apply family_sum_mem Rg A
  intro a _
  apply family_sum_mem Rg B
  intro b _
  by_cases h : a ≤ b
  · simpa only [sp, ite_eq_left h] using hs a b
  · simpa only [sp, ite_eq_right h] using hs b a

theorem cleared_two_mem (Rg : Subring (X → K)) (mass : List ℕ → X → K)
    (hm : ∀ w, mass w ∈ Rg) (A A₁ A₂ : List ℕ) (hA : A₁ ++ A₂ = A)
    (h1 : A₁.length < A.length) (h2 : A₂.length < A.length) (f g : X → K)
    (hf : f * den mass A₁ ∈ Rg) (hg : g * den mass A₂ ∈ Rg) :
    (fun x => f x * g x * pden mass A x) ∈ Rg := by
  have h := partition_cleared_product_mem Rg mass hm A [(A₁,f),(A₂,g)]
    (by simpa using hA) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl) <;> assumption)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl) <;> assumption)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  convert h using 1

theorem cleared_three_mem (Rg : Subring (X → K)) (mass : List ℕ → X → K)
    (hm : ∀ w, mass w ∈ Rg) (A A₁ A₂ A₃ : List ℕ) (hA : A₁ ++ A₂ ++ A₃ = A)
    (h1 : A₁.length < A.length) (h2 : A₂.length < A.length) (h3 : A₃.length < A.length)
    (f g h : X → K) (hf : f * den mass A₁ ∈ Rg) (hg : g * den mass A₂ ∈ Rg)
    (hh : h * den mass A₃ ∈ Rg) :
    (fun x => f x * g x * h x * pden mass A x) ∈ Rg := by
  have hp := partition_cleared_product_mem Rg mass hm A [(A₁,f),(A₂,g),(A₃,h)]
    (by simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc] using hA)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl) <;> assumption)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl) <;> assumption)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
  convert hp using 1
  funext x
  simp only [Pi.mul_apply]
  ring

theorem cleared_four_mem (Rg : Subring (X → K)) (mass : List ℕ → X → K)
    (hm : ∀ w, mass w ∈ Rg) (A A₁ A₂ A₃ A₄ : List ℕ)
    (hA : A₁ ++ A₂ ++ A₃ ++ A₄ = A)
    (h1 : A₁.length < A.length) (h2 : A₂.length < A.length)
    (h3 : A₃.length < A.length) (h4 : A₄.length < A.length)
    (f g h i : X → K) (hf : f * den mass A₁ ∈ Rg) (hg : g * den mass A₂ ∈ Rg)
    (hh : h * den mass A₃ ∈ Rg) (hi : i * den mass A₄ ∈ Rg) :
    (fun x => f x * g x * h x * i x * pden mass A x) ∈ Rg := by
  have hp := partition_cleared_product_mem Rg mass hm A [(A₁,f),(A₂,g),(A₃,h),(A₄,i)]
    (by simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc] using hA)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl) <;> assumption)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl) <;> assumption)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
  convert hp using 1
  funext x
  simp only [Pi.mul_apply]
  ring

private theorem fst_sum {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem snd_sum {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem infix_two {A : List ℕ} {a : List ℕ × List ℕ} (ha : a ∈ decomp2 A) :
    a.1.IsInfix A ∧ a.2.IsInfix A := by
  rw [← (decomp2_spec A a ha).2.2]
  constructor
  · exact List.IsPrefix.isInfix (List.prefix_append ..)
  · exact List.IsSuffix.isInfix (List.suffix_append ..)

private theorem infix_three {A : List ℕ} {a : List ℕ × List ℕ × List ℕ}
    (ha : a ∈ decomp3 A) :
    a.1.IsInfix A ∧ a.2.1.IsInfix A ∧ a.2.2.IsInfix A := by
  rw [← (decomp3_spec ha).2.2.2]
  constructor
  · exact (List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix
  constructor
  · exact (List.suffix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix
  · exact (List.suffix_append _ _).isInfix

private theorem infix_four {A : List ℕ} {a : List ℕ × List ℕ × List ℕ × List ℕ}
    (ha : a ∈ decomp4 A) :
    a.1.IsInfix A ∧ a.2.1.IsInfix A ∧ a.2.2.1.IsInfix A ∧ a.2.2.2.IsInfix A := by
  rw [← (decomp4_spec ha).2.2.2.2]
  constructor
  · exact (List.prefix_append _ _).isInfix.trans
      ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix)
  constructor
  · exact (List.suffix_append _ _).isInfix.trans
      ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix)
  constructor
  · exact (List.suffix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix
  · exact (List.suffix_append _ _).isInfix

/-- Clear BOTH literal components assuming only already-cleared shorter currents. -/
theorem numer_family_mem (Rg : Subring (X → K)) (s : X → ℕ → ℕ → K)
    (hs : ∀ i j, (fun x => s x i j) ∈ Rg) (A B : List ℕ)
    (hc : ∀ U V, U.IsInfix A → U.length < A.length →
      current0 s U V * den (massFamily s) U ∈ Rg ∧
      current2 s U V * den (massFamily s) U ∈ Rg) :
    (fun x => (numer (s x) A B).1 * pden (massFamily s) A x) ∈ Rg ∧
    (fun x => (numer (s x) A B).2 * pden (massFamily s) A x) ∈ Rg := by
  have hquad0 : (fun x => (quadPart (phi (s x)) A B).1 * pden (massFamily s) A x) ∈ Rg := by
    simp only [quadPart, fst_sum, List.map_map, Function.comp_def]
    apply family_sum_scaled_mem Rg (decomp2 A)
    intro a ha
    obtain ⟨h1,h2⟩ := decomp2_len ha
    obtain ⟨i1,i2⟩ := infix_two ha
    have hm := cleared_two_mem Rg (massFamily s) (massFamily_mem Rg s hs) A a.1 a.2
      (decomp2_spec A a ha).2.2 h1 h2
    apply family_sum_scaled_mem Rg (decomp2 B)
    intro b _
    apply family_sub_scaled_mem Rg
    · exact hm _ _ (hc _ _ i1 h1).1 (hc _ _ i2 h2).1
    · exact hm _ _ (hc _ _ i1 h1).1 (hc _ _ i2 h2).1
  have hquad2 : (fun x => (quadPart (phi (s x)) A B).2 * pden (massFamily s) A x) ∈ Rg := by
    simp only [quadPart, snd_sum, List.map_map, Function.comp_def]
    apply family_sum_scaled_mem Rg (decomp2 A)
    intro a ha
    obtain ⟨h1,h2⟩ := decomp2_len ha
    obtain ⟨i1,i2⟩ := infix_two ha
    have hm := cleared_two_mem Rg (massFamily s) (massFamily_mem Rg s hs) A a.1 a.2
      (decomp2_spec A a ha).2.2 h1 h2
    apply family_sum_scaled_mem Rg (decomp2 B)
    intro b _
    apply family_sub_scaled_mem Rg
    · apply family_add_scaled_mem Rg
      · exact hm _ _ (hc _ _ i1 h1).1 (hc _ _ i2 h2).2
      · exact hm _ _ (hc _ _ i1 h1).2 (hc _ _ i2 h2).1
    · apply family_add_scaled_mem Rg
      · exact hm _ _ (hc _ _ i1 h1).1 (hc _ _ i2 h2).2
      · exact hm _ _ (hc _ _ i1 h1).2 (hc _ _ i2 h2).1
  have hcub : (fun x => cubPart (s x) (phi (s x)) A B * pden (massFamily s) A x) ∈ Rg := by
    unfold cubPart
    apply family_sum_scaled_mem Rg (decomp3 A)
    intro a ha
    obtain ⟨h1,h2,h3⟩ := decomp3_len ha
    obtain ⟨i1,i2,i3⟩ := infix_three ha
    have hm := cleared_three_mem Rg (massFamily s) (massFamily_mem Rg s hs) A a.1 a.2.1 a.2.2
      (decomp3_spec ha).2.2.2 h1 h2 h3
    apply family_sum_scaled_mem Rg (decomp3 B)
    intro b _
    apply family_add_scaled_mem Rg
    all_goals
      apply family_prefactor_scaled_mem Rg _ _ _ (kdotFamily_mem Rg s hs _ _)
      repeat' first
        | apply family_add_scaled_mem Rg
        | apply family_sub_scaled_mem Rg
        | exact hm _ _ _ (hc _ _ i1 h1).1 (hc _ _ i2 h2).1 (hc _ _ i3 h3).1
  have hquart : (fun x => quartPart (phi (s x)) A B * pden (massFamily s) A x) ∈ Rg := by
    unfold quartPart
    apply family_sum_scaled_mem Rg (decomp4 A)
    intro a ha
    obtain ⟨h1,h2,h3,h4⟩ := decomp4_len ha
    obtain ⟨i1,i2,i3,i4⟩ := infix_four ha
    have hm := cleared_four_mem Rg (massFamily s) (massFamily_mem Rg s hs) A a.1 a.2.1 a.2.2.1 a.2.2.2
      (decomp4_spec ha).2.2.2.2 h1 h2 h3 h4
    apply family_sum_scaled_mem Rg (decomp4 B)
    intro b _
    repeat' first
      | apply family_add_scaled_mem Rg
      | apply family_sub_scaled_mem Rg
      | exact hm _ _ _ _ (hc _ _ i1 h1).1 (hc _ _ i2 h2).1 (hc _ _ i3 h3).1 (hc _ _ i4 h4).1
  exact ⟨hquad0, family_add_scaled_mem Rg _ _ _
    (family_add_scaled_mem Rg _ _ _ hquad2 hcub) hquart⟩

/-- Uniform, genuine polynomial-function membership; root regularity is needed
only for a current, never for its amputated numerator. -/
theorem literal_numer_current_cleared (Rg : Subring (X → K)) (s : X → ℕ → ℕ → K)
    (hs : ∀ i j, (fun x => s x i j) ∈ Rg) (A : List ℕ) :
    ( (∀ x, BGIntervalLocality172.ProperIntervalRegular (s x) A) → ∀ B,
      (fun x => (numer (s x) A B).1 * pden (massFamily s) A x) ∈ Rg ∧
      (fun x => (numer (s x) A B).2 * pden (massFamily s) A x) ∈ Rg ) ∧
    ( (∀ x, BGIntervalLocality172.IntervalRegular (s x) A) → ∀ B,
      current0 s A B * den (massFamily s) A ∈ Rg ∧
      current2 s A B * den (massFamily s) A ∈ Rg ) := by
  induction hn : A.length using Nat.strong_induction_on generalizing A with
  | h n ih =>
    have hnum (hr : ∀ x, BGIntervalLocality172.ProperIntervalRegular (s x) A) (B : List ℕ) := by
      apply numer_family_mem Rg s hs A B
      intro U V hi hl
      apply (ih U.length (by omega) U rfl).2 _ V
      intro x W hW h2
      exact hr x W (hW.trans hi) h2 (lt_of_le_of_lt hW.length_le hl)
    refine ⟨hnum, ?_⟩
    intro hr B
    by_cases hp : B.Perm A
    · by_cases h2 : 2 ≤ A.length
      · have hm : ∀ x, sA (s x) A ≠ 0 := fun x => hr x A (by simp) h2
        have hn0 := hnum (fun x U hu h2 _ => hr x U hu h2) B
        have hd := den_eq_mass_mul_pden (massFamily s) A h2
        have he0 : current0 s A B * den (massFamily s) A =
            (fun x => (numer (s x) A B).1 * pden (massFamily s) A x) := by
          funext x
          change (phi (s x) A B).1 * den (massFamily s) A x = _
          rw [phi_val (s x) h2 hp, hd]
          change (numer (s x) A B).1 / sA (s x) A *
            (sA (s x) A * pden (massFamily s) A x) = _
          field_simp [hm x]
        have he2 : current2 s A B * den (massFamily s) A =
            (fun x => (numer (s x) A B).2 * pden (massFamily s) A x) := by
          funext x
          change (phi (s x) A B).2 * den (massFamily s) A x = _
          rw [phi_val (s x) h2 hp, hd]
          change (numer (s x) A B).2 / sA (s x) A *
            (sA (s x) A * pden (massFamily s) A x) = _
          field_simp [hm x]
        exact ⟨he0 ▸ hn0.1, he2 ▸ hn0.2⟩
      · have hl : A.length = 0 ∨ A.length = 1 := by omega
        rcases hl with hl | hl
        · have hA : A = [] := List.length_eq_zero_iff.mp hl
          subst A
          have hz0 : current0 s [] B = 0 := by funext x; simp [current0, phi_nil]
          have hz2 : current2 s [] B = 0 := by funext x; simp [current2, phi_nil]
          rw [hz0, hz2, zero_mul]
          exact ⟨Rg.zero_mem, Rg.zero_mem⟩
        · have hB := hp.length_eq
          have hphi : ∀ x, phi (s x) A B = (1,0) := by
            intro x
            simp [phi, hl, phiFuel, hp, hB]
          have he : ivs A.length = ∅ := by
            ext q
            have hq : ¬ q ∈ ivs A.length := by
              intro hq
              have hq := mem_ivs.mp hq
              omega
            simp [hq]
          have hz0 : current0 s A B = 1 := by funext x; simp only [current0, hphi]; rfl
          have hz2 : current2 s A B = 0 := by funext x; simp only [current2, hphi]; rfl
          rw [hz0, hz2, den, he]
          simp only [Finset.prod_empty, mul_one]
          exact ⟨Rg.one_mem, Rg.zero_mem⟩
    · have hz0 : current0 s A B = 0 := by funext x; simp [current0, phi_zero_of_not_perm (s x) hp]
      have hz2 : current2 s A B = 0 := by funext x; simp [current2, phi_zero_of_not_perm (s x) hp]
      simpa only [hz0,hz2,zero_mul] using And.intro Rg.zero_mem Rg.zero_mem

end
end YMEYM.BGSquarefreeRecursion20261008
