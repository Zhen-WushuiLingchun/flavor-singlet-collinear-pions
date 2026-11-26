import YMEYM.DiskPeriodBG
import YMEYM.CayleySoftRegular

/-!
# The right suffix cut of the actual disk Berends–Giele double current

This file develops the regular-specialization and collapsed-momentum algebra needed
for the actual single-channel cut of `DiskPeriodBG.numer`.  The marked block is a
suffix in the first word and a prefix in the second word.  The relevant Laurent
specialization means existence of a power-series representative with specified
constant coefficient; it never means direct substitution into a rational quotient.
-/

set_option autoImplicit false

namespace YMEYM.BGRightCut140

open DiskPeriodBG CayleySoftRegular ChiralSoftRegular

noncomputable section

variable {K : Type*} [Field K]

/-- The coefficientwise endpoint of a Mandelstam power-series table. -/
def endpointTable (s : ℕ → ℕ → PowerSeries K) : ℕ → ℕ → K :=
  fun i j => PowerSeries.constantCoeff (s i j)

/-- The coefficientwise Laurent embedding of a Mandelstam power-series table. -/
def laurentTable (s : ℕ → ℕ → PowerSeries K) : ℕ → ℕ → LaurentSeries K :=
  fun i j => inclusion (s i j)

/-- The endpoint table after replacing the marked block `I` by the fresh label `q`.
Only pairings with `q` are changed; the self-pairing of the null collapsed leg is zero. -/
def collapsedTable (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ) : ℕ → ℕ → K :=
  fun i j =>
    if i = q then
      if j = q then 0 else (I.map fun k => sp s₀ k j).sum
    else if j = q then (I.map fun k => sp s₀ i k).sum
    else s₀ i j

theorem specializes_sub {x y : LaurentSeries K} {a b : K}
    (hx : Specializes x a) (hy : Specializes y b) : Specializes (x - y) (a - b) := by
  simpa [sub_eq_add_neg] using specializes_add hx (specializes_neg hy)

theorem sp_specializes (s : ℕ → ℕ → PowerSeries K) (i j : ℕ) :
    Specializes (sp (laurentTable s) i j) (sp (endpointTable s) i j) := by
  unfold sp laurentTable endpointTable
  split <;> exact ⟨_, rfl, rfl⟩

theorem sA_specializes (s : ℕ → ℕ → PowerSeries K) (A : List ℕ) :
    Specializes (sA (laurentTable s) A) (sA (endpointTable s) A) := by
  induction A with
  | nil => simpa [sA] using (specializes_zero (K := K))
  | cons a A ih =>
    simp only [sA]
    exact specializes_add
      (specializes_sum A (fun b => sp (laurentTable s) a b)
        (fun b => sp (endpointTable s) a b) (fun b _ => sp_specializes s a b)) ih

theorem kdot_specializes (s : ℕ → ℕ → PowerSeries K) (A B : List ℕ) :
    Specializes (kdot (laurentTable s) A B) (kdot (endpointTable s) A B) := by
  unfold kdot
  apply specializes_sum A
  intro a _
  exact specializes_sum B _ _ (fun b _ => sp_specializes s a b)

theorem sp_collapsed_external (s₀ : ℕ → ℕ → K) (I : List ℕ) (q i j : ℕ)
    (hi : i ≠ q) (hj : j ≠ q) :
    sp (collapsedTable s₀ I q) i j = sp s₀ i j := by
  simp only [sp, collapsedTable]
  split <;> simp [hi, hj]

theorem sp_collapsed_left (s₀ : ℕ → ℕ → K) (I : List ℕ) (q j : ℕ)
    (hj : j ≠ q) :
    sp (collapsedTable s₀ I q) q j = (I.map fun i => sp s₀ i j).sum := by
  by_cases h : q ≤ j
  · simp [sp, h, collapsedTable, hj]
  · have h' : j ≤ q := Nat.le_of_not_ge h
    simp only [sp, if_neg h, collapsedTable]
    simp only [ite_true, if_neg hj]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simpa only [sp] using (sp_comm s₀ j i)

theorem sp_collapsed_right (s₀ : ℕ → ℕ → K) (I : List ℕ) (q i : ℕ)
    (hi : i ≠ q) :
    sp (collapsedTable s₀ I q) i q = (I.map fun j => sp s₀ i j).sum := by
  rw [sp_comm]
  simpa only [sp_comm s₀] using sp_collapsed_left s₀ I q i hi


def SpecPair (x : LaurentSeries K × LaurentSeries K) (a : K × K) : Prop :=
  Specializes x.1 a.1 ∧ Specializes x.2 a.2

private theorem fst_list_sum_local {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem snd_list_sum_local {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem sublist_block_two {A : List ℕ} {p : List ℕ × List ℕ}
    (hp : p ∈ decomp2 A) : p.1.Sublist A ∧ p.2.Sublist A := by
  have he := (decomp2_spec A p hp).2.2
  constructor
  · rw [← he]
    exact List.sublist_append_left _ _
  · rw [← he]
    exact List.sublist_append_right _ _

theorem sublist_block_three {A : List ℕ} {p : List ℕ × List ℕ × List ℕ}
    (hp : p ∈ decomp3 A) :
    p.1.Sublist A ∧ p.2.1.Sublist A ∧ p.2.2.Sublist A := by
  have he := (decomp3_spec hp).2.2.2
  constructor
  · rw [← he]
    exact (List.sublist_append_left p.1 p.2.1).trans
      (List.sublist_append_left _ _)
  constructor
  · rw [← he]
    exact (List.sublist_append_right p.1 p.2.1).trans
      (List.sublist_append_left _ _)
  · rw [← he]
    exact List.sublist_append_right _ _

theorem sublist_block_four {A : List ℕ} {p : List ℕ × List ℕ × List ℕ × List ℕ}
    (hp : p ∈ decomp4 A) :
    p.1.Sublist A ∧ p.2.1.Sublist A ∧ p.2.2.1.Sublist A ∧ p.2.2.2.Sublist A := by
  have he := (decomp4_spec hp).2.2.2.2
  constructor
  · rw [← he]
    exact ((List.sublist_append_left p.1 p.2.1).trans
      (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  constructor
  · rw [← he]
    exact (List.sublist_append_right p.1 p.2.1).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  constructor
  · rw [← he]
    exact (List.sublist_append_right (p.1 ++ p.2.1) p.2.2.1).trans
      (List.sublist_append_left _ _)
  · rw [← he]
    exact List.sublist_append_right _ _

theorem quadPart_specializes (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ U V, U.Sublist A → U.length < A.length → SpecPair (ph U V) (ph₀ U V)) :
    SpecPair (quadPart ph A B) (quadPart ph₀ A B) := by
  constructor
  · simp only [quadPart, fst_list_sum_local, List.map_map, Function.comp_def]
    apply specializes_sum (decomp2 A)
    intro a ha
    have ha1 := (decomp2_len ha).1
    have ha2 := (decomp2_len ha).2
    obtain ⟨hs1, hs2⟩ := sublist_block_two ha
    apply specializes_sum (decomp2 B)
    intro b _
    apply specializes_sub
    · exact specializes_mul (h a.1 b.1 hs1 ha1).1 (h a.2 b.2 hs2 ha2).1
    · exact specializes_mul (h a.1 b.2 hs1 ha1).1 (h a.2 b.1 hs2 ha2).1
  · simp only [quadPart, snd_list_sum_local, List.map_map, Function.comp_def]
    apply specializes_sum (decomp2 A)
    intro a ha
    have ha1 := (decomp2_len ha).1
    have ha2 := (decomp2_len ha).2
    obtain ⟨hs1, hs2⟩ := sublist_block_two ha
    apply specializes_sum (decomp2 B)
    intro b _
    apply specializes_sub
    · exact specializes_add
        (specializes_mul (h a.1 b.1 hs1 ha1).1 (h a.2 b.2 hs2 ha2).2)
        (specializes_mul (h a.1 b.1 hs1 ha1).2 (h a.2 b.2 hs2 ha2).1)
    · exact specializes_add
        (specializes_mul (h a.1 b.2 hs1 ha1).1 (h a.2 b.1 hs2 ha2).2)
        (specializes_mul (h a.1 b.2 hs1 ha1).2 (h a.2 b.1 hs2 ha2).1)

theorem cubPart_specializes (s : ℕ → ℕ → PowerSeries K)
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ U V, U.Sublist A → U.length < A.length → SpecPair (ph U V) (ph₀ U V)) :
    Specializes (cubPart (laurentTable s) ph A B)
      (cubPart (endpointTable s) ph₀ A B) := by
  unfold cubPart
  apply specializes_sum (decomp3 A)
  intro a ha
  obtain ⟨ha1, ha2, ha3⟩ := decomp3_len ha
  obtain ⟨hs1, hs2, hs3⟩ := sublist_block_three ha
  apply specializes_sum (decomp3 B)
  intro b _
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact kdot_specializes s _ _
    | exact (h a.1 _ hs1 ha1).1
    | exact (h a.2.1 _ hs2 ha2).1
    | exact (h a.2.2 _ hs3 ha3).1

theorem quartPart_specializes
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ U V, U.Sublist A → U.length < A.length → SpecPair (ph U V) (ph₀ U V)) :
    Specializes (quartPart ph A B) (quartPart ph₀ A B) := by
  unfold quartPart
  apply specializes_sum (decomp4 A)
  intro a ha
  obtain ⟨ha1, ha2, ha3, ha4⟩ := decomp4_len ha
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sublist_block_four ha
  apply specializes_sum (decomp4 B)
  intro b _
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact (h a.1 _ hs1 ha1).1
    | exact (h a.2.1 _ hs2 ha2).1
    | exact (h a.2.2.1 _ hs3 ha3).1
    | exact (h a.2.2.2 _ hs4 ha4).1

theorem numerAux_specializes (s : ℕ → ℕ → PowerSeries K)
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K) (A B : List ℕ)
    (h : ∀ U V, U.Sublist A → U.length < A.length → SpecPair (ph U V) (ph₀ U V)) :
    SpecPair (numerAux (laurentTable s) ph A B)
      (numerAux (endpointTable s) ph₀ A B) := by
  constructor
  · exact (quadPart_specializes ph ph₀ A B h).1
  · exact specializes_add
      (specializes_add (quadPart_specializes ph ph₀ A B h).2
        (cubPart_specializes s ph ph₀ A B h))
      (quartPart_specializes ph ph₀ A B h)

/-- Every subword channel of length at least two is regular at the endpoint. -/
def RegularOn (s₀ : ℕ → ℕ → K) (A : List ℕ) : Prop :=
  ∀ U, U.Sublist A → 2 ≤ U.length → sA s₀ U ≠ 0

theorem regular_sublist (s₀ : ℕ → ℕ → K) {A U : List ℕ}
    (h : RegularOn s₀ A) (hU : U.Sublist A) : RegularOn s₀ U := by
  intro T hT hlen
  exact h T (hT.trans hU) hlen

theorem phi_specializes_of_regular (s : ℕ → ℕ → PowerSeries K) :
    ∀ A B, RegularOn (endpointTable s) A →
      SpecPair (phi (laurentTable s) A B) (phi (endpointTable s) A B) := by
  have main : ∀ n (A B : List ℕ), A.length = n → RegularOn (endpointTable s) A →
      SpecPair (phi (laurentTable s) A B) (phi (endpointTable s) A B) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A B hAn hreg
      by_cases hlen : 2 ≤ A.length
      · by_cases hp : B.Perm A
        · have hn := numerAux_specializes s (phi (laurentTable s))
              (phi (endpointTable s)) A B (fun U V hU hlt =>
                ih U.length (by omega) U V rfl (regular_sublist _ hreg hU))
          have hmass := sA_specializes s A
          have hmass0 := hreg A (List.Sublist.refl A) hlen
          rw [phi_val (laurentTable s) hlen hp,
            phi_val (endpointTable s) hlen hp]
          constructor
          · simpa only [numer, div_eq_mul_inv] using specializes_mul hn.1
              (specializes_inv hmass hmass0)
          · simpa only [numer, div_eq_mul_inv] using specializes_mul hn.2
              (specializes_inv hmass hmass0)
        · rw [phi_zero_of_not_perm (laurentTable s) hp,
            phi_zero_of_not_perm (endpointTable s) hp]
          exact ⟨specializes_zero, specializes_zero⟩
      · cases A with
        | nil =>
          simp [SpecPair, phi_nil, specializes_zero]
        | cons a A =>
          cases A with
          | nil =>
            cases B with
            | nil =>
              have hp : ¬ ([] : List ℕ).Perm [a] := by
                intro hp
                have := hp.length_eq
                simp at this
              rw [phi_zero_of_not_perm (laurentTable s) hp,
                phi_zero_of_not_perm (endpointTable s) hp]
              exact ⟨specializes_zero, specializes_zero⟩
            | cons b B =>
              cases B with
              | nil =>
                simp only [SpecPair, phi_single]
                constructor
                · by_cases hab : a = b
                  · simpa [hab] using (specializes_one (K := K))
                  · simpa [hab] using (specializes_zero (K := K))
                · exact specializes_zero
              | cons c B =>
                have hp : ¬ (b :: c :: B).Perm [a] := by
                  intro hp
                  have := hp.length_eq
                  simp at this
                rw [phi_zero_of_not_perm (laurentTable s) hp,
                  phi_zero_of_not_perm (endpointTable s) hp]
                exact ⟨specializes_zero, specializes_zero⟩
          | cons b t =>
            simp at hlen
  intro A B hreg
  exact main A.length A B rfl hreg

private theorem fst_sum_remainder {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.1 = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem snd_sum_remainder {R : Type*} [AddMonoid R] (l : List (R × R)) :
    l.sum.2 = (l.map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem proper_sublist_regular (s₀ : ℕ → ℕ → K) (x : ℕ) (I U : List ℕ)
    (hU : U.Sublist (x :: I)) (hproper : U.length < (x :: I).length)
    (hnot : ¬ U.Perm I)
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I → sA s₀ T ≠ 0) :
    RegularOn s₀ U := by
  intro T hT hT2
  have hTA : T.Sublist (x :: I) := hT.trans hU
  have hTproper : T.length < (x :: I).length :=
    lt_of_le_of_lt hT.length_le hproper
  have hTnot : ¬ T.Perm I := by
    intro hp
    have hTP : T.length = I.length := hp.length_eq
    have hTU : T.length = U.length := by
      have hle := hT.length_le
      simp only [List.length_cons] at hproper
      omega
    have heq := hT.eq_of_length hTU
    exact hnot (heq ▸ hp)
  exact hother T hTA hT2 hTproper hTnot

theorem strict_cut_sublist_regular (s₀ : ℕ → ℕ → K) (x : ℕ) (I U : List ℕ)
    (hU : U.Sublist I) (hproper : U.length < I.length)
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I → sA s₀ T ≠ 0) :
    RegularOn s₀ U := by
  intro T hT hT2
  have hTI : T.Sublist I := hT.trans hU
  have hTA : T.Sublist (x :: I) := hTI.trans (List.sublist_cons_self x I)
  have hTproper : T.length < (x :: I).length := by
    have hle := hT.length_le
    simp only [List.length_cons]
    omega
  have hTnot : ¬ T.Perm I := by
    intro hp
    have hTP : T.length = I.length := hp.length_eq
    have hle := hT.length_le
    omega
  exact hother T hTA hT2 hTproper hTnot

theorem unique_cut_sublist (x : ℕ) (I U : List ℕ) (hx : x ∉ I)
    (hU : U.Sublist (x :: I)) (hp : U.Perm I) : U = I := by
  rcases List.sublist_cons_iff.mp hU with h | ⟨r, rfl, hr⟩
  · exact h.eq_of_length hp.length_eq
  · have hxI : x ∈ I := hp.mem_iff.mp (by simp)
    exact (hx hxI).elim

theorem numer_cut_block_specializes (s : ℕ → ℕ → PowerSeries K) (x : ℕ)
    (I J : List ℕ)
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (numer (laurentTable s) I J) (numer (endpointTable s) I J) := by
  exact numerAux_specializes s _ _ I J (fun U V hU hlt =>
    phi_specializes_of_regular s U V
      (strict_cut_sublist_regular (endpointTable s) x I U hU hlt hother))

theorem cut_channel_ne_zero (s : ℕ → ℕ → PowerSeries K) (I : List ℕ)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U)) :
    sA (laurentTable s) I ≠ 0 := by
  rw [hcut]
  intro hzero
  have hps : PowerSeries.X * U = 0 :=
    (map_eq_zero_iff _ (HahnSeries.ofPowerSeries_injective)).mp hzero
  have hUnz : U ≠ 0 := by
    intro h
    exact hU (by rw [h]; simp)
  exact (mul_ne_zero PowerSeries.X_ne_zero hUnz) hps

theorem cut_block_current_specializes (s : ℕ → ℕ → PowerSeries K) (x : ℕ)
    (I J : List ℕ) (hI2 : 2 ≤ I.length) (hJ : J.Perm I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (sA (laurentTable s) I * (phi (laurentTable s) I J).1,
      sA (laurentTable s) I * (phi (laurentTable s) I J).2)
      (numer (endpointTable s) I J) := by
  have hne := cut_channel_ne_zero s I U hU hcut
  have hphi := phi_val (laurentTable s) hI2 hJ
  have hn := numer_cut_block_specializes s x I J hother
  constructor
  · rw [hphi]
    simpa only [mul_div_cancel₀ _ hne] using hn.1
  · rw [hphi]
    simpa only [mul_div_cancel₀ _ hne] using hn.2

theorem decomp2_append_singleton (J : List ℕ) (x : ℕ) (hJ : J ≠ []) :
    decomp2 (J ++ [x]) =
      (decomp2 J).map (fun p => (p.1, p.2 ++ [x])) ++ [(J, [x])] := by
  induction J using decomp2.induct with
  | case1 => exact (hJ rfl).elim
  | case2 a => rfl
  | case3 a b t ih =>
    simp only [decomp2, List.cons_append, List.map_cons, List.map_append]
    have hi := ih (by simp)
    simp only [List.cons_append] at hi
    rw [hi]
    simp [List.map_map, Function.comp_def, List.append_assoc]

private def quadVertex (ph : List ℕ → List ℕ → K × K)
    (a₁ a₂ b₁ b₂ : List ℕ) : K × K :=
  ((ph a₁ b₁).1 * (ph a₂ b₂).1 - (ph a₁ b₂).1 * (ph a₂ b₁).1,
   ((ph a₁ b₁).1 * (ph a₂ b₂).2 + (ph a₁ b₁).2 * (ph a₂ b₂).1) -
     ((ph a₁ b₂).1 * (ph a₂ b₁).2 + (ph a₁ b₂).2 * (ph a₂ b₁).1))

private theorem phi_single_zero_ne (r : ℕ → ℕ → K) (x : ℕ) (B : List ℕ)
    (hB : B ≠ [x]) : phi r [x] B = (0, 0) := by
  apply phi_zero_of_not_perm
  intro hp
  exact hB (List.perm_singleton.mp hp)

private theorem quadVertex_zero_of_single_ends (r : ℕ → ℕ → K)
    (x : ℕ) (I b₁ b₂ : List ℕ) (h₁ : b₁ ≠ [x]) (h₂ : b₂ ≠ [x]) :
    quadVertex (phi r) [x] I b₁ b₂ = (0, 0) := by
  simp [quadVertex, phi_single_zero_ne r x b₁ h₁,
    phi_single_zero_ne r x b₂ h₂]

theorem quad_first_block (r : ℕ → ℕ → K) (x : ℕ) (I J : List ℕ)
    (hI2 : 2 ≤ I.length) (hJ : J.Perm I) (hx : x ∉ I) :
    ((decomp2 (J ++ [x])).map fun b => quadVertex (phi r) [x] I b.1 b.2).sum =
      (-(phi r I J).1, -(phi r I J).2) := by
  have hJne : J ≠ [] := by
    intro h
    have hlen := hJ.length_eq
    simp [h] at hlen
    omega
  have hxJ : x ∉ J := by
    intro hxJ
    exact hx (hJ.mem_iff.mp hxJ)
  rw [decomp2_append_singleton J x hJne]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hzero : ((decomp2 J).map fun p =>
      quadVertex (phi r) [x] I p.1 (p.2 ++ [x])).sum = (0, 0) := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    have hspec := decomp2_spec J p hp
    have hp1sub : p.1.Sublist J := by
      rw [← hspec.2.2]
      exact List.sublist_append_left _ _
    have hp1ne : p.1 ≠ [x] := by
      intro heq
      have hxmem : x ∈ J := hp1sub.mem (by simp [heq])
      exact hxJ hxmem
    have hp2ne : p.2 ++ [x] ≠ [x] := by
      intro heq
      have hlen : p.2.length = 0 := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at this
        omega
      exact hspec.2.1 (List.length_eq_zero_iff.mp hlen)
    exact quadVertex_zero_of_single_ends r x I p.1 (p.2 ++ [x]) hp1ne hp2ne
  simp only [List.map_map, Function.comp_def] at *
  rw [hzero]
  have hJsingle : J ≠ [x] := by
    intro heq
    have hlen := hJ.length_eq
    simp [heq] at hlen
    omega
  simp [quadVertex, phi_single_zero_ne r x J hJsingle, phi_single]

private def quadRemainder (ph : List ℕ → List ℕ → K × K)
    (x : ℕ) (I B : List ℕ) : K × K :=
  ((decomp2 I).map fun a =>
    ((decomp2 B).map fun b => quadVertex ph (x :: a.1) a.2 b.1 b.2).sum).sum

theorem quadPart_single_split (ph : List ℕ → List ℕ → K × K)
    (x : ℕ) (I B : List ℕ) (hI : I ≠ []) :
    quadPart ph (x :: I) B =
      ((decomp2 B).map fun b => quadVertex ph [x] I b.1 b.2).sum +
      quadRemainder ph x I B := by
  cases I with
  | nil => exact (hI rfl).elim
  | cons i t =>
    simp [quadPart, quadRemainder, quadVertex, decomp2,
      List.map_map, Function.comp_def]

private theorem quadVertex_specializes
    (ph : List ℕ → List ℕ → LaurentSeries K × LaurentSeries K)
    (ph₀ : List ℕ → List ℕ → K × K)
    (a₁ a₂ b₁ b₂ : List ℕ)
    (h11 : SpecPair (ph a₁ b₁) (ph₀ a₁ b₁))
    (h12 : SpecPair (ph a₁ b₂) (ph₀ a₁ b₂))
    (h21 : SpecPair (ph a₂ b₁) (ph₀ a₂ b₁))
    (h22 : SpecPair (ph a₂ b₂) (ph₀ a₂ b₂)) :
    SpecPair (quadVertex ph a₁ a₂ b₁ b₂)
      (quadVertex ph₀ a₁ a₂ b₁ b₂) := by
  constructor
  · exact specializes_sub (specializes_mul h11.1 h22.1)
      (specializes_mul h12.1 h21.1)
  · exact specializes_sub
      (specializes_add (specializes_mul h11.1 h22.2)
        (specializes_mul h11.2 h22.1))
      (specializes_add (specializes_mul h12.1 h21.2)
        (specializes_mul h12.2 h21.1))

private theorem other_split_regular (s₀ : ℕ → ℕ → K) (x : ℕ) (I : List ℕ)
    (hx : x ∉ I)
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I → sA s₀ T ≠ 0)
    (a : List ℕ × List ℕ) (ha : a ∈ decomp2 I) :
    RegularOn s₀ (x :: a.1) ∧ RegularOn s₀ a.2 := by
  have hs := decomp2_spec I a ha
  have hl := decomp2_len ha
  have hsub1 : a.1.Sublist I := by
    rw [← hs.2.2]
    exact List.sublist_append_left _ _
  have hsub2 : a.2.Sublist I := by
    rw [← hs.2.2]
    exact List.sublist_append_right _ _
  have hxnot : ¬ (x :: a.1).Perm I := by
    intro hp
    have hxI : x ∈ I := hp.mem_iff.mp (by simp)
    exact hx hxI
  have h2not : ¬ a.2.Perm I := by
    intro hp
    have hpLen := hp.length_eq
    omega
  constructor
  · apply proper_sublist_regular s₀ x I (x :: a.1)
      (hsub1.cons_cons x) (by simp only [List.length_cons]; omega) hxnot hother
  · apply proper_sublist_regular s₀ x I a.2
      (hsub2.trans (List.sublist_cons_self x I))
      (by simp only [List.length_cons]; omega) h2not hother

theorem quadRemainder_specializes (s : ℕ → ℕ → PowerSeries K)
    (x : ℕ) (I B : List ℕ) (hx : x ∉ I)
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair (quadRemainder (phi (laurentTable s)) x I B)
      (quadRemainder (phi (endpointTable s)) x I B) := by
  constructor
  · simp only [quadRemainder, fst_sum_remainder, List.map_map, Function.comp_def]
    apply specializes_sum (decomp2 I)
    intro a ha
    obtain ⟨hreg1,hreg2⟩ := other_split_regular (endpointTable s) x I hx hother a ha
    apply specializes_sum (decomp2 B)
    intro b _
    exact (quadVertex_specializes (phi (laurentTable s)) (phi (endpointTable s))
      (x :: a.1) a.2 b.1 b.2
      (phi_specializes_of_regular s _ _ hreg1)
      (phi_specializes_of_regular s _ _ hreg1)
      (phi_specializes_of_regular s _ _ hreg2)
      (phi_specializes_of_regular s _ _ hreg2)).1
  · simp only [quadRemainder, snd_sum_remainder, List.map_map, Function.comp_def]
    apply specializes_sum (decomp2 I)
    intro a ha
    obtain ⟨hreg1,hreg2⟩ := other_split_regular (endpointTable s) x I hx hother a ha
    apply specializes_sum (decomp2 B)
    intro b _
    exact (quadVertex_specializes (phi (laurentTable s)) (phi (endpointTable s))
      (x :: a.1) a.2 b.1 b.2
      (phi_specializes_of_regular s _ _ hreg1)
      (phi_specializes_of_regular s _ _ hreg1)
      (phi_specializes_of_regular s _ _ hreg2)
      (phi_specializes_of_regular s _ _ hreg2)).2

theorem cut_channel_specializes_zero (s : ℕ → ℕ → PowerSeries K) (I : List ℕ)
    (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U)) :
    CayleySoftRegular.Specializes (sA (laurentTable s) I) (0 : K) := by
  rw [hcut]
  exact ⟨PowerSeries.X * U, rfl, by simp⟩

theorem quadPart_single_cut_specializes (s : ℕ → ℕ → PowerSeries K)
    (x : ℕ) (I J : List ℕ) (hI2 : 2 ≤ I.length) (hJ : J.Perm I) (hx : x ∉ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair
      (sA (laurentTable s) I * (quadPart (phi (laurentTable s)) (x :: I) (J ++ [x])).1,
       sA (laurentTable s) I * (quadPart (phi (laurentTable s)) (x :: I) (J ++ [x])).2)
      (-(numer (endpointTable s) I J).1, -(numer (endpointTable s) I J).2) := by
  have hquad : quadPart (phi (laurentTable s)) (x :: I) (J ++ [x]) =
      (-(phi (laurentTable s) I J).1, -(phi (laurentTable s) I J).2) +
      quadRemainder (phi (laurentTable s)) x I (J ++ [x]) := by
    rw [quadPart_single_split _ x I _ (by intro h; simp [h] at hI2)]
    rw [quad_first_block _ x I J hI2 hJ hx]
  have hcur := cut_block_current_specializes s x I J hI2 hJ U hU hcut hother
  have hrem := quadRemainder_specializes s x I (J ++ [x]) hx hother
  have hzero := cut_channel_specializes_zero s I U hcut
  constructor
  · rw [hquad]
    simp only [Prod.fst_add]
    have h := specializes_add (specializes_neg hcur.1)
      (specializes_mul hzero hrem.1)
    convert h using 1 <;> ring
  · rw [hquad]
    simp only [Prod.snd_add]
    have h := specializes_add (specializes_neg hcur.2)
      (specializes_mul hzero hrem.2)
    convert h using 1 <;> ring

private theorem short_block_regular (s₀ : ℕ → ℕ → K) (x : ℕ) (I V : List ℕ)
    (hV : V.Sublist (x :: I)) (hlen : V.length < I.length)
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I → sA s₀ T ≠ 0) :
    RegularOn s₀ V := by
  have hnot : ¬ V.Perm I := by
    intro hp
    have := hp.length_eq
    omega
  apply proper_sublist_regular s₀ x I V hV
    (by simp only [List.length_cons]; omega) hnot hother

private theorem decomp3_blocks_short (x : ℕ) (I : List ℕ)
    (a : List ℕ × List ℕ × List ℕ) (ha : a ∈ decomp3 (x :: I)) :
    a.1.length < I.length ∧ a.2.1.length < I.length ∧ a.2.2.length < I.length := by
  obtain ⟨h1, h2, h3, he⟩ := decomp3_spec ha
  have hn1 : 0 < a.1.length := List.length_pos_iff.mpr h1
  have hn2 : 0 < a.2.1.length := List.length_pos_iff.mpr h2
  have hn3 : 0 < a.2.2.length := List.length_pos_iff.mpr h3
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons] at hl
  omega

private theorem decomp4_blocks_short (x : ℕ) (I : List ℕ)
    (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 (x :: I)) :
    a.1.length < I.length ∧ a.2.1.length < I.length ∧
      a.2.2.1.length < I.length ∧ a.2.2.2.length < I.length := by
  obtain ⟨h1, h2, h3, h4, he⟩ := decomp4_spec ha
  have hn1 : 0 < a.1.length := List.length_pos_iff.mpr h1
  have hn2 : 0 < a.2.1.length := List.length_pos_iff.mpr h2
  have hn3 : 0 < a.2.2.1.length := List.length_pos_iff.mpr h3
  have hn4 : 0 < a.2.2.2.length := List.length_pos_iff.mpr h4
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons] at hl
  omega

theorem cubPart_single_regular (s : ℕ → ℕ → PowerSeries K)
    (x : ℕ) (I B : List ℕ)
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    CayleySoftRegular.Specializes
      (cubPart (laurentTable s) (phi (laurentTable s)) (x :: I) B)
      (cubPart (endpointTable s) (phi (endpointTable s)) (x :: I) B) := by
  unfold cubPart
  apply specializes_sum (decomp3 (x :: I))
  intro a ha
  obtain ⟨hl1, hl2, hl3⟩ := decomp3_blocks_short x I a ha
  obtain ⟨hs1, hs2, hs3⟩ := sublist_block_three ha
  have hr1 := short_block_regular (endpointTable s) x I a.1 hs1 hl1 hother
  have hr2 := short_block_regular (endpointTable s) x I a.2.1 hs2 hl2 hother
  have hr3 := short_block_regular (endpointTable s) x I a.2.2 hs3 hl3 hother
  apply specializes_sum (decomp3 B)
  intro b _
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact kdot_specializes s _ _
    | exact (phi_specializes_of_regular s a.1 _ hr1).1
    | exact (phi_specializes_of_regular s a.2.1 _ hr2).1
    | exact (phi_specializes_of_regular s a.2.2 _ hr3).1

theorem quartPart_single_regular (s : ℕ → ℕ → PowerSeries K)
    (x : ℕ) (I B : List ℕ)
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    CayleySoftRegular.Specializes
      (quartPart (phi (laurentTable s)) (x :: I) B)
      (quartPart (phi (endpointTable s)) (x :: I) B) := by
  unfold quartPart
  apply specializes_sum (decomp4 (x :: I))
  intro a ha
  obtain ⟨hl1, hl2, hl3, hl4⟩ := decomp4_blocks_short x I a ha
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sublist_block_four ha
  have hr1 := short_block_regular (endpointTable s) x I a.1 hs1 hl1 hother
  have hr2 := short_block_regular (endpointTable s) x I a.2.1 hs2 hl2 hother
  have hr3 := short_block_regular (endpointTable s) x I a.2.2.1 hs3 hl3 hother
  have hr4 := short_block_regular (endpointTable s) x I a.2.2.2 hs4 hl4 hother
  apply specializes_sum (decomp4 B)
  intro b _
  repeat' first
    | apply specializes_add
    | apply specializes_sub
    | apply specializes_mul
    | exact (phi_specializes_of_regular s a.1 _ hr1).1
    | exact (phi_specializes_of_regular s a.2.1 _ hr2).1
    | exact (phi_specializes_of_regular s a.2.2.1 _ hr3).1
    | exact (phi_specializes_of_regular s a.2.2.2 _ hr4).1

/-- The complete actual BG numerator cut when the outer side has one ordinary leg.
The internal marked block `I` and its ordering `J` have arbitrary length. -/
theorem numer_single_cut_specializes (s : ℕ → ℕ → PowerSeries K)
    (x : ℕ) (I J : List ℕ) (hI2 : 2 ≤ I.length) (hJ : J.Perm I) (hx : x ∉ I)
    (U : PowerSeries K) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U))
    (hother : ∀ T, T.Sublist (x :: I) → 2 ≤ T.length →
      T.length < (x :: I).length → ¬ T.Perm I →
        sA (endpointTable s) T ≠ 0) :
    SpecPair
      (sA (laurentTable s) I * (numer (laurentTable s) (x :: I) (J ++ [x])).1,
       sA (laurentTable s) I * (numer (laurentTable s) (x :: I) (J ++ [x])).2)
      (-(numer (endpointTable s) I J).1, -(numer (endpointTable s) I J).2) := by
  have hq := quadPart_single_cut_specializes s x I J hI2 hJ hx U hU hcut hother
  have hc := cubPart_single_regular s x I (J ++ [x]) hother
  have ht := quartPart_single_regular s x I (J ++ [x]) hother
  have hz := cut_channel_specializes_zero s I U hcut
  constructor
  · simpa only [numer, numerAux] using hq.1
  · have h := specializes_add
        (specializes_add hq.2 (specializes_mul hz hc))
        (specializes_mul hz ht)
    convert h using 1 <;> simp only [numer, numerAux, add_zero, zero_add] <;> ring

theorem mass_append (s : ℕ → ℕ → K) (A B : List ℕ) :
    sA s (A ++ B) = sA s A + sA s B + kdot s A B := by
  induction A with
  | nil => simp [sA, kdot]
  | cons a A ih =>
    simp only [List.cons_append, sA, List.map_append, List.sum_append, ih,
      kdot, List.map_cons, List.sum_cons]
    ring

private theorem double_sum_swap_local {α β : Type*} (A : List α) (B : List β)
    (f : α → β → K) :
    ((A.map fun a => (B.map fun b => f a b).sum)).sum =
      ((B.map fun b => (A.map fun a => f a b).sum)).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [List.sum_map_add]

theorem dot_comm (s : ℕ → ℕ → K) (A B : List ℕ) :
    kdot s A B = kdot s B A := by
  unfold kdot
  rw [double_sum_swap_local]
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply List.map_congr_left
  intro a _
  exact sp_comm s a b

theorem mass_collapsed_external (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (A : List ℕ) (hq : q ∉ A) :
    sA (collapsedTable s₀ I q) A = sA s₀ A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have ha : a ≠ q := by
      intro h
      exact hq (by simp [h])
    have hA : q ∉ A := by
      intro h
      exact hq (by simp [h])
    simp only [sA, ih hA]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have hbq : b ≠ q := by
      intro h
      exact hA (by simpa [h] using hb)
    exact sp_collapsed_external s₀ I q a b ha hbq

theorem dot_collapsed_right (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (A : List ℕ) (hq : q ∉ A) :
    kdot (collapsedTable s₀ I q) A [q] = kdot s₀ A I := by
  unfold kdot
  congr 1
  apply List.map_congr_left
  intro a ha
  have haq : a ≠ q := by
    intro h
    exact hq (by simpa [h] using ha)
  simp [sp_collapsed_right s₀ I q a haq]

theorem dot_collapsed_left (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (A : List ℕ) (hq : q ∉ A) :
    kdot (collapsedTable s₀ I q) [q] A = kdot s₀ I A := by
  rw [dot_comm, dot_collapsed_right s₀ I q A hq, dot_comm]

theorem mass_collapsed_suffix (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (A : List ℕ) (hq : q ∉ A) :
    sA (collapsedTable s₀ I q) (A ++ [q]) =
      sA s₀ (A ++ I) - sA s₀ I := by
  rw [mass_append, mass_append, mass_collapsed_external s₀ I q A hq,
    dot_collapsed_right s₀ I q A hq]
  simp only [sA, List.map_nil, List.sum_nil, add_zero]
  ring

theorem dot_append_left (s : ℕ → ℕ → K) (A B C : List ℕ) :
    kdot s (A ++ B) C = kdot s A C + kdot s B C := by
  simp [kdot, List.map_append, List.sum_append]

theorem dot_append_right (s : ℕ → ℕ → K) (A B C : List ℕ) :
    kdot s A (B ++ C) = kdot s A B + kdot s A C := by
  rw [dot_comm, dot_append_left, dot_comm s B A, dot_comm s C A]

theorem dot_collapsed_external (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (A B : List ℕ) (hA : q ∉ A) (hB : q ∉ B) :
    kdot (collapsedTable s₀ I q) A B = kdot s₀ A B := by
  unfold kdot
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  have haq : a ≠ q := by
    intro h
    exact hA (by simpa [h] using ha)
  have hbq : b ≠ q := by
    intro h
    exact hB (by simpa [h] using hb)
  exact sp_collapsed_external s₀ I q a b haq hbq

theorem dot_collapsed_left_block (s₀ : ℕ → ℕ → K) (I : List ℕ) (q : ℕ)
    (A B : List ℕ) (hA : q ∉ A) (hB : q ∉ B) :
    kdot (collapsedTable s₀ I q) (A ++ [q]) B = kdot s₀ (A ++ I) B := by
  rw [dot_append_left, dot_append_left,
    dot_collapsed_external s₀ I q A B hA hB,
    dot_collapsed_left s₀ I q B hB]

theorem specializes_unique {y : LaurentSeries K} {a b : K}
    (ha : CayleySoftRegular.Specializes y a)
    (hb : CayleySoftRegular.Specializes y b) : a = b := by
  obtain ⟨A, hA, hA0⟩ := ha
  obtain ⟨B, hB, hB0⟩ := hb
  have hAB : A = B := HahnSeries.ofPowerSeries_injective (hA.trans hB.symm)
  calc
    a = PowerSeries.constantCoeff A := hA0.symm
    _ = PowerSeries.constantCoeff B := congrArg _ hAB
    _ = b := hB0

theorem cut_mass_endpoint_zero (s : ℕ → ℕ → PowerSeries K) (I : List ℕ)
    (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U)) :
    sA (endpointTable s) I = 0 := by
  exact specializes_unique (sA_specializes s I)
    (cut_channel_specializes_zero s I U hcut)

theorem mass_collapsed_suffix_at_cut (s : ℕ → ℕ → PowerSeries K)
    (I : List ℕ) (q : ℕ) (A : List ℕ) (hq : q ∉ A)
    (U : PowerSeries K)
    (hcut : sA (laurentTable s) I = inclusion (PowerSeries.X * U)) :
    sA (collapsedTable (endpointTable s) I q) (A ++ [q]) =
      sA (endpointTable s) (A ++ I) := by
  rw [mass_collapsed_suffix _ I q A hq, cut_mass_endpoint_zero s I U hcut]
  ring
end

end YMEYM.BGRightCut140
