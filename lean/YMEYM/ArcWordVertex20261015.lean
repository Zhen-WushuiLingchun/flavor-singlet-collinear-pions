import YMEYM.ArcOddSplits20261015
import YMEYM.CayleyEulerCharge20261014
import YMEYM.CayleyCurrentWords20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.CayleyTraceWordAdapter20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ArcWordVertex20261015.lean`.
Original SHA-256 `a2f202b9d63583e42e87e24d775e0da0b33eb149b59caf7b34b477bdbb3f27dd`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ArcWordVertex20261015

open MvPolynomial
open YMEYM.TraceWordPDeriv20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyWordMatrix20261014
open YMEYM.CayleyCurrentWords20261014
open YMEYM.CayleyTraceWordAdapter20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.ArcOddSplits20261015

noncomputable section

variable {R ι : Type*} [CommRing R]

def slotFreq : Slot ι → (ι → R) → R
  | .field, _ => 1
  | .first mu, Ω => Ω mu
  | .second mu nu, Ω => Ω mu * Ω nu

def cutVertex (root : Slot ι) (rest : List (Slot ι)) (Ωs : List (ι → R)) (Ω0 : ι → R) : R :=
  if rest.length = Ωs.length then slotFreq root Ω0 * (List.zipWith slotFreq rest Ωs).prod else 0

def wordVertex (ss : List (Slot ι)) (Ωs : List (ι → R)) (Ω0 : ι → R) : R :=
  ((cyclicCuts [] ss).map fun cut => cutVertex cut.1 cut.2 Ωs Ω0).sum

def listVertex (ws : Words R ι) (Ωs : List (ι → R)) (Ω0 : ι → R) : R :=
  (ws.map fun t => t.1 * wordVertex t.2 Ωs Ω0).sum

def blockMomentum {α : Type*} (k : ι → α → R) (w : List α) : ι → R :=
  fun mu => (w.map (k mu)).sum

def fourierMomentum (ii : R) (K : ι → R) : ι → R := fun mu => ii * K mu

variable [Fintype ι]

def kineticVertex (g : ι → ι → R) (ii half : R) (Ωs : List (ι → R)) (Ω0 : ι → R) : R :=
  listVertex (kineticTraceWords g ii half (Ωs.length + 1)) Ωs Ω0

def l6Vertex (g : ι → ι → R) (ii third : R) (Ωs : List (ι → R)) (Ω0 : ι → R) : R :=
  listVertex (l6TraceWords g ii third (Ωs.length + 1)) Ωs Ω0

def V0 (g : ι → ι → R) (ii half : R) (Ks : List (ι → R)) (K0 : ι → R) : R :=
  kineticVertex g ii half (Ks.map (fourierMomentum ii)) (fourierMomentum ii K0)

def V2 (g : ι → ι → R) (ii third : R) (Ks : List (ι → R)) (K0 : ι → R) : R :=
  l6Vertex g ii third (Ks.map (fourierMomentum ii)) (fourierMomentum ii K0)

section Length

def WordsLength (n : ℕ) (ws : Words R ι) : Prop := ∀ t ∈ ws, t.2.length = n

def TensorLength (n : ℕ) (f : WordTensor R ι) : Prop := ∀ x, WordsLength n (f x)

omit [Fintype ι] in
theorem tensorLength_congr {a b : ℕ} (h : a = b) {f : WordTensor R ι} (hf : TensorLength a f) :
    TensorLength b f := h ▸ hf

omit [Fintype ι] in
theorem wordsLength_append {n : ℕ} {f h : Words R ι} (hf : WordsLength n f) (hh : WordsLength n h) :
    WordsLength n (f ++ h) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  exacts [hf t ht, hh t ht]

omit [Fintype ι] in
theorem wordsLength_scale {n : ℕ} (r : R) {f : Words R ι} (hf : WordsLength n f) :
    WordsLength n (scaleWords r f) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hf u hu

omit [Fintype ι] in
theorem wordsLength_product {a b : ℕ} {f h : Words R ι} (hf : WordsLength a f) (hh : WordsLength b h) :
    WordsLength (a + b) (productWords f h) := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  simp [hf u hu, hh v hv]

omit [Fintype ι] in
theorem tensorLength_scale {n : ℕ} (r : R) {f : WordTensor R ι} (hf : TensorLength n f) :
    TensorLength n (wordScale r f) := fun x => wordsLength_scale r (hf x)

omit [Fintype ι] in
theorem tensorLength_add {n : ℕ} {f h : WordTensor R ι} (hf : TensorLength n f) (hh : TensorLength n h) :
    TensorLength n (wordAdd f h) := fun x => wordsLength_append (hf x) (hh x)

omit [Fintype ι] in
theorem tensorLength_product {a b : ℕ} (r : ℕ) {f h : WordTensor R ι}
    (hf : TensorLength a f) (hh : TensorLength b h) : TensorLength (a + b) (wordProduct r f h) :=
  fun x => wordsLength_product (hf x) (hh _)

omit [Fintype ι] in
theorem tensorLength_permute {n r : ℕ} (p : Fin r ≃ Fin r) {f : WordTensor R ι}
    (hf : TensorLength n f) : TensorLength n (wordPermute p f) := fun _ => hf _

omit [Fintype ι] in
theorem tensorLength_sum {β : Type*} {n : ℕ} (s : Finset β) (F : β → WordTensor R ι)
    (hF : ∀ b ∈ s, TensorLength n (F b)) : TensorLength n (wordSum s F) := by
  intro x t ht
  obtain ⟨b, hb, ht⟩ := List.mem_flatMap.mp ht
  exact hF b (Finset.mem_toList.mp hb) x t ht

omit [Fintype ι] in
theorem tensorLength_series (r : ℕ) (F H : ℕ → WordTensor R ι)
    (hF : ∀ k, TensorLength k (F k)) (hH : ∀ k, TensorLength k (H k)) (n : ℕ) :
    TensorLength n (wordSeriesProduct r F H n) := by
  apply tensorLength_sum
  intro kl hkl
  exact tensorLength_congr (Finset.HasAntidiagonal.mem_antidiagonal.mp hkl) (tensorLength_product r (hF _) (hH _))

omit [Fintype ι] in
theorem identityWords_length : TensorLength 0 (identityWords (R := R) (ι := ι)) := by
  intro x t ht
  simp only [identityWords, List.mem_singleton] at ht
  subst ht
  rfl

omit [Fintype ι] in
theorem pionWords_length : TensorLength 1 (pionWords (R := R) (ι := ι)) := by
  intro x t ht
  simp only [pionWords, List.mem_singleton] at ht
  subst ht
  rfl

omit [Fintype ι] in
theorem firstWords_length : TensorLength 1 (firstWords (R := R) (ι := ι)) := by
  intro x t ht
  simp only [firstWords, List.mem_singleton] at ht
  subst ht
  rfl

omit [Fintype ι] in
theorem secondWords_length : TensorLength 1 (secondWords (R := R) (ι := ι)) := by
  intro x t ht
  simp only [secondWords, List.mem_singleton] at ht
  subst ht
  rfl

omit [Fintype ι] in
theorem pionPowerWords_length (n : ℕ) : TensorLength n (pionPowerWords (R := R) (ι := ι) n) := by
  induction n with
  | zero => exact identityWords_length
  | succ n ih => exact tensorLength_product 0 ih pionWords_length

omit [Fintype ι] in
theorem powerResponseWords_length (n : ℕ) :
    TensorLength n (powerResponseWords (R := R) (ι := ι) n) := by
  induction n with
  | zero => intro x t ht; simp [powerResponseWords] at ht
  | succ n ih =>
    exact tensorLength_add (tensorLength_product 1 ih pionWords_length)
      (tensorLength_product 0 (pionPowerWords_length n) firstWords_length)

omit [Fintype ι] in
theorem currentWords_length (ii : R) (n : ℕ) :
    TensorLength (n + 1) (currentWords (ι := ι) ii n) := by
  apply tensorLength_sum
  intro kl hkl
  have he : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  apply tensorLength_scale
  exact tensorLength_congr (by omega)
    (tensorLength_product 1 (tensorLength_product 0 (pionPowerWords_length kl.1) firstWords_length)
      (pionPowerWords_length kl.2))

omit [Fintype ι] in
theorem fullCurrentWords_length (ii : R) (n : ℕ) :
    TensorLength n (fullCurrentWords (ι := ι) ii n) := by
  cases n with
  | zero => intro x t ht; simp [fullCurrentWords] at ht
  | succ n => exact currentWords_length ii n

omit [Fintype ι] in
theorem derivativeCurrentWords_length (ii : R) (n : ℕ) :
    TensorLength n (derivativeCurrentWords (ι := ι) ii n) := by
  cases n with
  | zero => intro x t ht; simp [derivativeCurrentWords] at ht
  | succ n =>
    apply tensorLength_sum
    intro kl hkl
    have he : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
    apply tensorLength_scale
    apply tensorLength_add
    · apply tensorLength_add
      · exact tensorLength_congr (by omega)
          (tensorLength_product 2 (tensorLength_product 1 (powerResponseWords_length kl.1) firstWords_length)
            (pionPowerWords_length kl.2))
      · exact tensorLength_congr (by omega)
          (tensorLength_product 2 (tensorLength_product 0 (pionPowerWords_length kl.1) secondWords_length)
            (pionPowerWords_length kl.2))
    · exact tensorLength_permute swapTwo (tensorLength_congr (by omega)
        (tensorLength_product 1 (tensorLength_product 0 (pionPowerWords_length kl.1) firstWords_length)
          (powerResponseWords_length kl.2)))

omit [Fintype ι] in
theorem covariantCurrentWords_length (ii : R) (n : ℕ) :
    TensorLength n (covariantCurrentWords (ι := ι) ii n) := by
  apply tensorLength_add (derivativeCurrentWords_length ii n)
  apply tensorLength_scale
  apply tensorLength_sum
  intro kl hkl
  have he : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  have hp := tensorLength_congr he
    (tensorLength_product 1 (fullCurrentWords_length (ι := ι) ii kl.1) (fullCurrentWords_length ii kl.2))
  exact tensorLength_add hp (tensorLength_scale (-1) (tensorLength_permute swapTwo hp))

omit [Fintype ι] in
theorem jjWords_length (ii : R) (n : ℕ) : TensorLength n (jjWords (ι := ι) ii n) :=
  tensorLength_series 1 _ _ (fullCurrentWords_length ii) (fullCurrentWords_length ii) n

omit [Fintype ι] in
theorem ddWords_length (ii : R) (n : ℕ) : TensorLength n (ddWords (ι := ι) ii n) :=
  tensorLength_series 2 _ _ (covariantCurrentWords_length ii) (covariantCurrentWords_length ii) n

omit [Fintype ι] in
theorem ddjWords_length (ii : R) (n : ℕ) : TensorLength n (ddjWords (ι := ι) ii n) :=
  tensorLength_series 4 _ _ (ddWords_length ii) (fullCurrentWords_length ii) n

omit [Fintype ι] in
theorem ddjjWords_length (ii : R) (n : ℕ) : TensorLength n (ddjjWords (ι := ι) ii n) :=
  tensorLength_series 5 _ _ (ddjWords_length ii) (fullCurrentWords_length ii) n

omit [Fintype ι] in
theorem jjjWords_length (ii : R) (n : ℕ) : TensorLength n (jjjWords (ι := ι) ii n) :=
  tensorLength_series 2 _ _ (jjWords_length ii) (fullCurrentWords_length ii) n

omit [Fintype ι] in
theorem jjjjWords_length (ii : R) (n : ℕ) : TensorLength n (jjjjWords (ι := ι) ii n) :=
  tensorLength_series 3 _ _ (jjjWords_length ii) (fullCurrentWords_length ii) n

omit [Fintype ι] in
theorem jjjjjWords_length (ii : R) (n : ℕ) : TensorLength n (jjjjjWords (ι := ι) ii n) :=
  tensorLength_series 4 _ _ (jjjjWords_length ii) (fullCurrentWords_length ii) n

omit [Fintype ι] in
theorem sixJWords_length (ii : R) (n : ℕ) : TensorLength n (sixJWords (ι := ι) ii n) :=
  tensorLength_series 5 _ _ (jjjjjWords_length ii) (fullCurrentWords_length ii) n

omit [Fintype ι] in
theorem contractedWords_length {β : Type*} {n : ℕ} (s : Finset β) (weight : β → R)
    (frame : β → ℕ → ι) (words : WordTensor R ι) (hw : TensorLength n words) :
    WordsLength n (contractedWords s weight frame words) := by
  intro t ht
  obtain ⟨z, _, ht⟩ := List.mem_flatMap.mp ht
  exact wordsLength_scale _ (hw _) t ht

theorem pairTraceWords_length {n : ℕ} (g : ι → ι → R) (words : WordTensor R ι)
    (hw : TensorLength n words) : WordsLength n (pairTraceWords g words) :=
  contractedWords_length _ _ _ _ hw

theorem sixTraceWords_length {n : ℕ} (g : ι → ι → R) (p : Fin 6 ≃ Fin 6) (words : WordTensor R ι)
    (hw : TensorLength n words) : WordsLength n (sixTraceWords g p words) :=
  contractedWords_length _ _ _ _ hw

theorem kineticTraceWords_length (g : ι → ι → R) (ii half : R) (n : ℕ) :
    WordsLength n (kineticTraceWords g ii half n) :=
  wordsLength_scale _ (pairTraceWords_length g _ (jjWords_length ii n))

theorem l6TraceWords_length (g : ι → ι → R) (ii third : R) (n : ℕ) :
    WordsLength n (l6TraceWords g ii third n) := by
  have c1 := sixTraceWords_length g layoutC1 _ (ddjjWords_length (ι := ι) ii n)
  have c2 := sixTraceWords_length g layoutC2 _ (ddjjWords_length (ι := ι) ii n)
  have t2 := sixTraceWords_length g layoutT2 _ (sixJWords_length (ι := ι) ii n)
  have t3 := sixTraceWords_length g layoutT3 _ (sixJWords_length (ι := ι) ii n)
  have t4 := sixTraceWords_length g layoutT4 _ (sixJWords_length (ι := ι) ii n)
  have t5 := sixTraceWords_length g layoutT5 _ (sixJWords_length (ι := ι) ii n)
  unfold l6TraceWords
  refine wordsLength_append (wordsLength_append (wordsLength_append (wordsLength_append
    (wordsLength_scale _ (wordsLength_append c1 (wordsLength_scale _ c2)))
    (wordsLength_scale _ t2)) (wordsLength_scale _ t3)) (wordsLength_scale _ t4)) (wordsLength_scale _ t5)

end Length

section Vertex

omit [Fintype ι] in
theorem cyclicCuts_length : ∀ (before ss : List (Slot ι)) (cut : Slot ι × List (Slot ι)),
    cut ∈ cyclicCuts before ss → cut.2.length + 1 = ss.length + before.length
  | _, [], _, hcut => by simp [cyclicCuts] at hcut
  | before, s :: ss, cut, hcut => by
      rw [cyclicCuts, List.mem_cons] at hcut
      rcases hcut with rfl | hcut
      · simp only [List.length_append, List.length_cons]
        omega
      · have := cyclicCuts_length (before ++ [s]) ss cut hcut
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega

omit [Fintype ι] in
theorem wordVertex_eq_zero (ss : List (Slot ι)) (Ωs : List (ι → R)) (Ω0 : ι → R)
    (h : ss.length ≠ Ωs.length + 1) : wordVertex ss Ωs Ω0 = 0 := by
  unfold wordVertex
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨cut, hcut, rfl⟩ := List.mem_map.mp hx
  have hl := cyclicCuts_length [] ss cut hcut
  simp only [List.length_nil, add_zero] at hl
  unfold cutVertex
  rw [ite_eq_right (by omega)]

omit [Fintype ι] in
theorem listVertex_eq_zero {n : ℕ} (ws : Words R ι) (hws : WordsLength n ws)
    (Ωs : List (ι → R)) (Ω0 : ι → R) (h : n ≠ Ωs.length + 1) : listVertex ws Ωs Ω0 = 0 := by
  unfold listVertex
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  rw [wordVertex_eq_zero t.2 Ωs Ω0 (by rw [hws t ht]; exact h), mul_zero]

omit [Fintype ι] in
theorem listVertex_append (f h : Words R ι) (Ωs : List (ι → R)) (Ω0 : ι → R) :
    listVertex (f ++ h) Ωs Ω0 = listVertex f Ωs Ω0 + listVertex h Ωs Ω0 := by
  simp [listVertex, List.map_append, List.sum_append]

omit [Fintype ι] in
theorem listVertex_scale (r : R) (f : Words R ι) (Ωs : List (ι → R)) (Ω0 : ι → R) :
    listVertex (scaleWords r f) Ωs Ω0 = r * listVertex f Ωs Ω0 := by
  unfold listVertex scaleWords
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [mul_assoc]

omit [Fintype ι] in
theorem listVertex_finset_flatMap {β : Type*} (s : Finset β) (F : β → Words R ι)
    (Ωs : List (ι → R)) (Ω0 : ι → R) :
    listVertex (s.toList.flatMap F) Ωs Ω0 = ∑ b ∈ s, listVertex (F b) Ωs Ω0 := by
  unfold listVertex
  rw [sum_map_flatMap]
  exact Finset.sum_map_toList s _

theorem listVertex_kinetic_degree (g : ι → ι → R) (ii half : R) (d : ℕ)
    (Ωs : List (ι → R)) (Ω0 : ι → R) :
    listVertex (kineticTraceWords g ii half d) Ωs Ω0 =
      if d = Ωs.length + 1 then kineticVertex g ii half Ωs Ω0 else 0 := by
  split_ifs with hd
  · subst hd; rfl
  · exact listVertex_eq_zero _ (kineticTraceWords_length g ii half d) Ωs Ω0 hd

theorem listVertex_l6_degree (g : ι → ι → R) (ii third : R) (d : ℕ)
    (Ωs : List (ι → R)) (Ω0 : ι → R) :
    listVertex (l6TraceWords g ii third d) Ωs Ω0 =
      if d = Ωs.length + 1 then l6Vertex g ii third Ωs Ω0 else 0 := by
  split_ifs with hd
  · subst hd; rfl
  · exact listVertex_eq_zero _ (l6TraceWords_length g ii third d) Ωs Ω0 hd

theorem listVertex_interaction (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (Ωs : List (ι → R)) (Ω0 : ι → R) :
    listVertex (interactionTraceWords g ii half third coupling cutoff) Ωs Ω0 =
      (if 3 ≤ Ωs.length + 1 ∧ Ωs.length + 1 ≤ cutoff then kineticVertex g ii half Ωs Ω0 else 0) +
        coupling * (if 4 ≤ Ωs.length + 1 ∧ Ωs.length + 1 ≤ cutoff then l6Vertex g ii third Ωs Ω0 else 0) := by
  unfold interactionTraceWords
  rw [listVertex_append, listVertex_scale, listVertex_finset_flatMap, listVertex_finset_flatMap]
  simp only [listVertex_kinetic_degree, listVertex_l6_degree]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hk3 : (Ωs.length + 1 ∈ (Finset.range (cutoff + 1)).filter (fun d => 3 ≤ d)) ↔
      (3 ≤ Ωs.length + 1 ∧ Ωs.length + 1 ≤ cutoff) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hk4 : (Ωs.length + 1 ∈ (Finset.range (cutoff + 1)).filter (fun d => 4 ≤ d)) ↔
      (4 ≤ Ωs.length + 1 ∧ Ωs.length + 1 ≤ cutoff) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [hk3, hk4]

theorem listVertex_interaction_proper (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (Ωs : List (ι → R)) (Ω0 : ι → R) (h3 : 3 ≤ Ωs.length) (hcut : Ωs.length + 1 ≤ cutoff) :
    listVertex (interactionTraceWords g ii half third coupling cutoff) Ωs Ω0 =
      kineticVertex g ii half Ωs Ω0 + coupling * l6Vertex g ii third Ωs Ω0 := by
  rw [listVertex_interaction, ite_eq_left ⟨by omega, hcut⟩, ite_eq_left ⟨by omega, hcut⟩]

theorem listVertex_interaction_single (g : ι → ι → R) (ii half third coupling : R) (cutoff : ℕ)
    (Ω Ω0 : ι → R) :
    listVertex (interactionTraceWords g ii half third coupling cutoff) [Ω] Ω0 = 0 := by
  rw [listVertex_interaction, ite_eq_right (by simp), ite_eq_right (by simp), mul_zero, add_zero]

end Vertex

end

end YMEYM.ArcWordVertex20261015

