import YMEYM.ActualArcEulerOddSplits20261015
import YMEYM.ActualArcProductCoefficient20261015
import YMEYM.ActualKineticEuler20261014
import YMEYM.ArcOddSplits20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.CayleyCurrentCharge20261014
import YMEYM.CayleyCurrentWords20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CayleyTraceWordAdapter20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.CycleArcCombinatorics20261014
import YMEYM.CyclicColorEvaluation20261014
import YMEYM.PolynomialProperOrder20261014
import YMEYM.ProperEulerCurrentStep20261014
import YMEYM.ProperEulerFiniteCurrent20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/ActualArcOrderedBG20261015.lean`.
Original SHA-256 `fd83bc5bd9286b8c94c79d681086aa959c89825912c0638c7c6ee959913f79ae`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.ActualArcOrderedBG20261015

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.ActualKineticEuler20261014
open YMEYM.ProperEulerCurrentStep20261014
open YMEYM.ProperEulerFiniteCurrent20261014
open YMEYM.CayleyFiniteEulerWard20261014
open YMEYM.CayleyCurrentCharge20261014
open YMEYM.CycleArcCombinatorics20261014
open YMEYM.TraceWordPDeriv20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyDensityContractions20261014
open YMEYM.CayleyWordMatrix20261014
open YMEYM.CayleyCurrentWords20261014
open YMEYM.CayleyTraceWordAdapter20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.ActualCurrentTraceBridge20261014
open YMEYM.ArcOddSplits20261015
open YMEYM.ArcWordVertex20261015
open YMEYM.ActualArcProductCoefficient20261015
open YMEYM.ActualArcEulerOddSplits20261015

noncomputable section

section Naturality

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] (f : R →+* S)

def mapWords (ws : Words R ι) : Words S ι := ws.map fun t => (f t.1, t.2)

def mapTensor (T : WordTensor R ι) : WordTensor S ι := fun x => mapWords f (T x)

theorem mapWords_append (a b : Words R ι) : mapWords f (a ++ b) = mapWords f a ++ mapWords f b := by
  simp [mapWords]

theorem mapWords_scale (r : R) (ws : Words R ι) :
    mapWords f (scaleWords r ws) = scaleWords (f r) (mapWords f ws) := by
  simp [mapWords, scaleWords, Function.comp_def, map_mul]

theorem mapWords_product (a b : Words R ι) :
    mapWords f (productWords a b) = productWords (mapWords f a) (mapWords f b) := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    change mapWords f (b.map (fun u => (t.1 * u.1, t.2 ++ u.2)) ++ productWords a b) =
      (mapWords f b).map (fun u => (f t.1 * u.1, t.2 ++ u.2)) ++ productWords (mapWords f a) (mapWords f b)
    rw [mapWords_append, ih]
    congr 1
    simp only [mapWords, List.map_map]
    apply List.map_congr_left
    intro u _
    simp [map_mul]

theorem mapWords_flatMap {β : Type*} (l : List β) (G : β → Words R ι) :
    mapWords f (l.flatMap G) = l.flatMap fun b => mapWords f (G b) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, List.flatMap_cons, mapWords_append, ih]

theorem mapTensor_scale (r : R) (T : WordTensor R ι) :
    mapTensor f (wordScale r T) = wordScale (f r) (mapTensor f T) := by
  funext x
  exact mapWords_scale f r (T x)

theorem mapTensor_add (A B : WordTensor R ι) :
    mapTensor f (wordAdd A B) = wordAdd (mapTensor f A) (mapTensor f B) := by
  funext x
  exact mapWords_append f (A x) (B x)

theorem mapTensor_product (r : ℕ) (A B : WordTensor R ι) :
    mapTensor f (wordProduct r A B) = wordProduct r (mapTensor f A) (mapTensor f B) := by
  funext x
  exact mapWords_product f _ _

theorem mapTensor_permute {r : ℕ} (p : Fin r ≃ Fin r) (T : WordTensor R ι) :
    mapTensor f (wordPermute p T) = wordPermute p (mapTensor f T) := rfl

theorem mapTensor_sum {β : Type*} (s : Finset β) (F : β → WordTensor R ι) :
    mapTensor f (wordSum s F) = wordSum s (fun b => mapTensor f (F b)) := by
  funext x
  exact mapWords_flatMap f _ _

theorem map_identityWords : mapTensor f (identityWords (R := R) (ι := ι)) = identityWords := by
  funext x
  simp [mapTensor, mapWords, identityWords]

theorem map_pionWords : mapTensor f (pionWords (R := R) (ι := ι)) = pionWords := by
  funext x
  simp [mapTensor, mapWords, pionWords]

theorem map_firstWords : mapTensor f (firstWords (R := R) (ι := ι)) = firstWords := by
  funext x
  simp [mapTensor, mapWords, firstWords]

theorem map_secondWords : mapTensor f (secondWords (R := R) (ι := ι)) = secondWords := by
  funext x
  simp [mapTensor, mapWords, secondWords]

theorem map_pionPowerWords (n : ℕ) :
    mapTensor f (pionPowerWords (R := R) (ι := ι) n) = pionPowerWords n := by
  induction n with
  | zero => exact map_identityWords f
  | succ n ih => simp only [pionPowerWords, mapTensor_product, ih, map_pionWords]

theorem map_powerResponseWords (n : ℕ) :
    mapTensor f (powerResponseWords (R := R) (ι := ι) n) = powerResponseWords n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powerResponseWords, mapTensor_add, mapTensor_product, ih, map_pionWords,
      map_pionPowerWords, map_firstWords]

theorem map_currentWords (ii : R) (n : ℕ) :
    mapTensor f (currentWords (ι := ι) ii n) = currentWords (f ii) n := by
  simp only [currentWords, mapTensor_sum, mapTensor_scale, mapTensor_product, map_pionPowerWords,
    map_firstWords, map_mul, map_pow, map_neg]

theorem map_fullCurrentWords (ii : R) (n : ℕ) :
    mapTensor f (fullCurrentWords (ι := ι) ii n) = fullCurrentWords (f ii) n := by
  cases n with
  | zero => rfl
  | succ n => simp only [fullCurrentWords, map_currentWords]

theorem map_derivativeCurrentWords (ii : R) (n : ℕ) :
    mapTensor f (derivativeCurrentWords (ι := ι) ii n) = derivativeCurrentWords (f ii) n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [derivativeCurrentWords, mapTensor_sum, mapTensor_scale, mapTensor_add, mapTensor_product,
      mapTensor_permute, map_powerResponseWords, map_pionPowerWords, map_firstWords, map_secondWords,
      map_mul, map_pow, map_neg]

theorem map_covariantCurrentWords (ii : R) (n : ℕ) :
    mapTensor f (covariantCurrentWords (ι := ι) ii n) = covariantCurrentWords (f ii) n := by
  simp only [covariantCurrentWords, mapTensor_add, mapTensor_scale, mapTensor_sum, mapTensor_product,
    mapTensor_permute, map_derivativeCurrentWords, map_fullCurrentWords, map_neg, map_one]

theorem map_jjWords (ii : R) (n : ℕ) : mapTensor f (jjWords (ι := ι) ii n) = jjWords (f ii) n := by
  simp only [jjWords, wordSeriesProduct, mapTensor_sum, mapTensor_product, map_fullCurrentWords]

theorem map_ddWords (ii : R) (n : ℕ) : mapTensor f (ddWords (ι := ι) ii n) = ddWords (f ii) n := by
  simp only [ddWords, wordSeriesProduct, mapTensor_sum, mapTensor_product, map_covariantCurrentWords]

theorem map_ddjWords (ii : R) (n : ℕ) : mapTensor f (ddjWords (ι := ι) ii n) = ddjWords (f ii) n := by
  simp only [ddjWords, wordSeriesProduct, mapTensor_sum, mapTensor_product, map_ddWords,
    map_fullCurrentWords]

theorem map_ddjjWords (ii : R) (n : ℕ) : mapTensor f (ddjjWords (ι := ι) ii n) = ddjjWords (f ii) n := by
  simp only [ddjjWords, wordSeriesProduct, mapTensor_sum, mapTensor_product, map_ddjWords,
    map_fullCurrentWords]

theorem map_jjjWords (ii : R) (n : ℕ) : mapTensor f (jjjWords (ι := ι) ii n) = jjjWords (f ii) n := by
  simp only [jjjWords, wordSeriesProduct, mapTensor_sum, mapTensor_product, map_jjWords,
    map_fullCurrentWords]

theorem map_jjjjWords (ii : R) (n : ℕ) : mapTensor f (jjjjWords (ι := ι) ii n) = jjjjWords (f ii) n := by
  simp only [jjjjWords, wordSeriesProduct, mapTensor_sum, mapTensor_product, map_jjjWords,
    map_fullCurrentWords]

theorem map_jjjjjWords (ii : R) (n : ℕ) :
    mapTensor f (jjjjjWords (ι := ι) ii n) = jjjjjWords (f ii) n := by
  simp only [jjjjjWords, wordSeriesProduct, mapTensor_sum, mapTensor_product, map_jjjjWords,
    map_fullCurrentWords]

theorem map_sixJWords (ii : R) (n : ℕ) : mapTensor f (sixJWords (ι := ι) ii n) = sixJWords (f ii) n := by
  simp only [sixJWords, wordSeriesProduct, mapTensor_sum, mapTensor_product, map_jjjjjWords,
    map_fullCurrentWords]

theorem map_contractedWords {β : Type*} (s : Finset β) (weight : β → R) (frame : β → ℕ → ι)
    (T : WordTensor R ι) :
    mapWords f (contractedWords s weight frame T) =
      contractedWords s (fun z => f (weight z)) frame (mapTensor f T) := by
  unfold contractedWords
  rw [mapWords_flatMap]
  congr 1
  funext z
  exact mapWords_scale f (weight z) (T (frame z))

theorem map_pairTraceWords (g : ι → ι → R) (T : WordTensor R ι) :
    mapWords f (pairTraceWords g T) = pairTraceWords (fun a b => f (g a b)) (mapTensor f T) := by
  unfold pairTraceWords
  exact map_contractedWords f _ _ _ _

theorem map_sixTraceWords (g : ι → ι → R) (p : Fin 6 ≃ Fin 6) (T : WordTensor R ι) :
    mapWords f (sixTraceWords g p T) = sixTraceWords (fun a b => f (g a b)) p (mapTensor f T) := by
  unfold sixTraceWords
  rw [map_contractedWords]
  congr 1
  funext z
  obtain ⟨mu, alpha, nu, beta, rho, gamma⟩ := z
  simp only [map_mul]

theorem map_kineticTraceWords (g : ι → ι → R) (ii half : R) (n : ℕ) :
    mapWords f (kineticTraceWords g ii half n) = kineticTraceWords (fun a b => f (g a b)) (f ii) (f half) n := by
  simp only [kineticTraceWords, mapWords_scale, map_pairTraceWords, map_jjWords]

theorem map_l6TraceWords (g : ι → ι → R) (ii third : R) (n : ℕ) :
    mapWords f (l6TraceWords g ii third n) = l6TraceWords (fun a b => f (g a b)) (f ii) (f third) n := by
  simp only [l6TraceWords, mapWords_append, mapWords_scale, map_sixTraceWords, map_ddjjWords,
    map_sixJWords, map_neg, map_mul, map_one, map_ofNat]

theorem slotFreq_map (s : Slot ι) (Ω : ι → R) : slotFreq s (fun mu => f (Ω mu)) = f (slotFreq s Ω) := by
  cases s <;> simp [slotFreq, map_mul]

theorem zipWith_slotFreq_map : ∀ (ss : List (Slot ι)) (Ωs : List (ι → R)),
    List.zipWith slotFreq ss (Ωs.map fun Ω mu => f (Ω mu)) = (List.zipWith slotFreq ss Ωs).map f
  | [], _ => by simp
  | _ :: _, [] => by simp
  | s :: ss, Ω :: Ωs => by
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [zipWith_slotFreq_map ss Ωs, slotFreq_map]

theorem cutVertex_map (root : Slot ι) (rest : List (Slot ι)) (Ωs : List (ι → R)) (Ω0 : ι → R) :
    cutVertex root rest (Ωs.map fun Ω mu => f (Ω mu)) (fun mu => f (Ω0 mu)) =
      f (cutVertex root rest Ωs Ω0) := by
  unfold cutVertex
  rw [List.length_map]
  split_ifs
  · rw [zipWith_slotFreq_map, slotFreq_map, map_mul, map_list_prod]
  · simp

theorem wordVertex_map (ss : List (Slot ι)) (Ωs : List (ι → R)) (Ω0 : ι → R) :
    wordVertex ss (Ωs.map fun Ω mu => f (Ω mu)) (fun mu => f (Ω0 mu)) = f (wordVertex ss Ωs Ω0) := by
  unfold wordVertex
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro cut _
  exact cutVertex_map f _ _ _ _

theorem listVertex_map (ws : Words R ι) (Ωs : List (ι → R)) (Ω0 : ι → R) :
    listVertex (mapWords f ws) (Ωs.map fun Ω mu => f (Ω mu)) (fun mu => f (Ω0 mu)) =
      f (listVertex ws Ωs Ω0) := by
  unfold listVertex mapWords
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, map_mul, wordVertex_map]

theorem kineticVertex_map (g : ι → ι → R) (ii half : R) (Ωs : List (ι → R)) (Ω0 : ι → R) :
    kineticVertex (fun a b => f (g a b)) (f ii) (f half) (Ωs.map fun Ω mu => f (Ω mu)) (fun mu => f (Ω0 mu)) =
      f (kineticVertex g ii half Ωs Ω0) := by
  unfold kineticVertex
  rw [List.length_map, ← map_kineticTraceWords, listVertex_map]

theorem l6Vertex_map (g : ι → ι → R) (ii third : R) (Ωs : List (ι → R)) (Ω0 : ι → R) :
    l6Vertex (fun a b => f (g a b)) (f ii) (f third) (Ωs.map fun Ω mu => f (Ω mu)) (fun mu => f (Ω0 mu)) =
      f (l6Vertex g ii third Ωs Ω0) := by
  unfold l6Vertex
  rw [List.length_map, ← map_l6TraceWords, listVertex_map]

theorem fourierMomentum_map_list (ii : R) (Ks : List (ι → R)) :
    (Ks.map fun K mu => f (K mu)).map (fourierMomentum (f ii)) =
      (Ks.map (fourierMomentum ii)).map fun K mu => f (K mu) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro K _
  funext mu
  simp [fourierMomentum, map_mul]

theorem fourierMomentum_map (ii : R) (K0 : ι → R) :
    fourierMomentum (f ii) (fun mu => f (K0 mu)) = fun mu => f (fourierMomentum ii K0 mu) := by
  funext mu
  simp [fourierMomentum, map_mul]

theorem V0_map (g : ι → ι → R) (ii half : R) (Ks : List (ι → R)) (K0 : ι → R) :
    V0 (fun a b => f (g a b)) (f ii) (f half) (Ks.map fun K mu => f (K mu)) (fun mu => f (K0 mu)) =
      f (V0 g ii half Ks K0) := by
  unfold V0
  rw [fourierMomentum_map_list, fourierMomentum_map, kineticVertex_map]

theorem V2_map (g : ι → ι → R) (ii third : R) (Ks : List (ι → R)) (K0 : ι → R) :
    V2 (fun a b => f (g a b)) (f ii) (f third) (Ks.map fun K mu => f (K mu)) (fun mu => f (K0 mu)) =
      f (V2 g ii third Ks K0) := by
  unfold V2
  rw [fourierMomentum_map_list, fourierMomentum_map, l6Vertex_map]

theorem blockMomentum_map {α : Type*} (k : ι → α → R) (w : List α) :
    blockMomentum (fun mu x => f (k mu x)) w = fun mu => f (blockMomentum k w mu) := by
  funext mu
  have e := map_list_sum f (w.map (k mu))
  rw [List.map_map] at e
  exact e.symm

theorem metricSquare_map (g : ι → ι → R) (K : ι → R) :
    metricSquare (fun a b => f (g a b)) (fun mu => f (K mu)) = f (metricSquare g K) := by
  simp only [metricSquare, map_sum, map_mul]

end Naturality

section BG

variable {K α ι : Type*} [CommRing K] [Fintype ι]

def leibniz : List (K × K) → K
  | [] => 0
  | x :: xs => x.2 * (xs.map Prod.fst).prod + x.1 * leibniz xs

def bgSource0 (g : ι → ι → K) (ii half : K) (k : ι → α → K) (J : List α → K × K) (w : List α) : K :=
  ((oddSplits w).map fun p =>
    V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k w) * ((p.map J).map Prod.fst).prod).sum

def bgSource2 (g : ι → ι → K) (ii half third : K) (k : ι → α → K) (J : List α → K × K) (w : List α) : K :=
  ((oddSplits w).map fun p =>
    V2 g ii third (p.map (blockMomentum k)) (-blockMomentum k w) * ((p.map J).map Prod.fst).prod +
      V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k w) * leibniz (p.map J)).sum

def bgStep (g : ι → ι → K) (ii half third : K) (k : ι → α → K) (inv : List α → K)
    (J : List α → K × K) (w : List α) : K × K :=
  if w.length = 1 then (1, 0) else
    (-(inv w * bgSource0 g ii half k J w), -(inv w * bgSource2 g ii half third k J w))

def bgCurrent (g : ι → ι → K) (ii half third : K) (k : ι → α → K) (inv : List α → K) :
    ℕ → List α → K × K
  | 0 => fun _ => (0, 0)
  | n + 1 => bgStep g ii half third k inv (bgCurrent g ii half third k inv n)

theorem bgCurrent_succ_single (g : ι → ι → K) (ii half third : K) (k : ι → α → K) (inv : List α → K)
    (n : ℕ) (w : List α) (hw : w.length = 1) :
    bgCurrent g ii half third k inv (n + 1) w = (1, 0) := by
  change bgStep g ii half third k inv (bgCurrent g ii half third k inv n) w = _
  unfold bgStep
  rw [ite_eq_left hw]

theorem bgCurrent_succ_of_ne (g : ι → ι → K) (ii half third : K) (k : ι → α → K) (inv : List α → K)
    (n : ℕ) (w : List α) (hw : w.length ≠ 1) :
    bgCurrent g ii half third k inv (n + 1) w =
      (-(inv w * bgSource0 g ii half k (bgCurrent g ii half third k inv n) w),
        -(inv w * bgSource2 g ii half third k (bgCurrent g ii half third k inv n) w)) := by
  change bgStep g ii half third k inv (bgCurrent g ii half third k inv n) w = _
  unfold bgStep
  rw [ite_eq_right hw]

end BG

section Dual

variable {K : Type*} [CommRing K]

theorem dual_list_sum {β : Type*} (L : List β) (F : β → TrivSqZeroExt K K) (A B : β → K)
    (h : ∀ p ∈ L, (F p).fst = A p ∧ (F p).snd = B p) :
    (L.map F).sum.fst = (L.map A).sum ∧ (L.map F).sum.snd = (L.map B).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    obtain ⟨i1, i2⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    constructor
    · simp only [List.map_cons, List.sum_cons, TrivSqZeroExt.fst_add, h1, i1]
    · simp only [List.map_cons, List.sum_cons, TrivSqZeroExt.snd_add, h2, i2]

theorem dual_list_prod {β : Type*} (L : List β) (F : β → TrivSqZeroExt K K) (J : β → K × K)
    (h : ∀ b ∈ L, (F b).fst = (J b).1 ∧ (F b).snd = (J b).2) :
    (L.map F).prod.fst = ((L.map J).map Prod.fst).prod ∧ (L.map F).prod.snd = leibniz (L.map J) := by
  induction L with
  | nil => simp [leibniz]
  | cons b L ih =>
    obtain ⟨h1, h2⟩ := h b List.mem_cons_self
    obtain ⟨i1, i2⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    constructor
    · simp only [List.map_cons, List.prod_cons, TrivSqZeroExt.fst_mul, h1, i1]
    · simp only [List.map_cons, List.prod_cons, TrivSqZeroExt.snd_mul, h1, h2, i1, i2, leibniz,
        smul_eq_mul, op_smul_eq_mul]
      ring

end Dual

section Actual

variable {ι : Type*} [Fintype ι] {h : ℕ} [NeZero h]

theorem actual_endpoint_single {R : Type*} [CommRing R] (g : ι → ι → R) (ii half third coupling : R)
    (cutoff : ℕ) (omega : ι → Fin h → R)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel g omega d)) (i : Fin h) :
    endpointCoefficient (actualCayleyCurrent g ii half third coupling cutoff omega hreg cyclicWave)
      (pathWord id i 1) = 1 := by
  rw [endpointCoefficient_arc _ i one_pos]
  change (currentAtStage Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff) g omega hreg
    cyclicWave (Fintype.card (Fin h) - 2) (i, advance i 1)).coeff (pathDegree i 1) = 1
  rw [currentAtStage_stable Prod.swap half (finiteCayleyInteraction g ii half third coupling cutoff) g omega hreg
    cyclicWave 0 (pathDegree i 1) (le_of_eq (pathDegree_degree i 1)) _ (Nat.zero_le _) (i, advance i 1)]
  change (seedPolynomial cyclicWave (i, advance i 1)).coeff (pathDegree i 1) = 1
  have hrot : advance i 1 = finRotate h i := by
    simp [advance, finRotate_apply]
    rfl
  have hp1 : pathDegree i 1 = Finsupp.single i 1 := by simpa using pathDegree_succ i 0
  rw [literal_cycle_seed, ite_eq_left hrot, hp1]
  simp

theorem blockMomentum_inl {K α : Type*} [CommRing K] (k : ι → α → K) (w : List α) :
    blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K)) w =
      fun mu => TrivSqZeroExt.inl (blockMomentum k w mu) :=
  blockMomentum_map (TrivSqZeroExt.inlHom K K) k w

theorem V0_inl {K : Type*} [CommRing K] (g : ι → ι → K) (ii half : K) (Ks : List (ι → K)) (K0 : ι → K) :
    V0 (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K)) (TrivSqZeroExt.inl ii)
        (TrivSqZeroExt.inl half) (Ks.map fun K mu => TrivSqZeroExt.inl (K mu)) (fun mu => TrivSqZeroExt.inl (K0 mu)) =
      TrivSqZeroExt.inl (V0 g ii half Ks K0) :=
  V0_map (TrivSqZeroExt.inlHom K K) g ii half Ks K0

theorem V2_inl {K : Type*} [CommRing K] (g : ι → ι → K) (ii third : K) (Ks : List (ι → K)) (K0 : ι → K) :
    V2 (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K)) (TrivSqZeroExt.inl ii)
        (TrivSqZeroExt.inl third) (Ks.map fun K mu => TrivSqZeroExt.inl (K mu)) (fun mu => TrivSqZeroExt.inl (K0 mu)) =
      TrivSqZeroExt.inl (V2 g ii third Ks K0) :=
  V2_map (TrivSqZeroExt.inlHom K K) g ii third Ks K0

theorem metricSquare_inl {K : Type*} [CommRing K] (g : ι → ι → K) (Kv : ι → K) :
    metricSquare (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K)) (fun mu => TrivSqZeroExt.inl (Kv mu)) =
      TrivSqZeroExt.inl (metricSquare g Kv) :=
  metricSquare_map (TrivSqZeroExt.inlHom K K) g Kv

theorem actual_current_ordered_BG {K : Type*} [CommRing K] (g : ι → ι → K) (ii half third : K)
    (hii : ii * ii = -1) (hhalf : 2 * half = 1) (cutoff : ℕ) (hcutoff : h ≤ cutoff)
    (k : ι → Fin h → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel
      (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
      (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) d))
    (inv : List (Fin h) → K)
    (hinv : ∀ (i : Fin h) (m : ℕ), 3 ≤ m → m < h → m % 2 = 1 →
      metricSquare g (blockMomentum k (pathWord id i m)) * inv (pathWord id i m) = 1) :
    ∀ (n : ℕ) (i : Fin h) (m : ℕ), 0 < m → m < h → m ≤ n →
      (endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
          (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
          cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg cyclicWave)
          (pathWord id i m)).fst = (bgCurrent g ii half third k inv n (pathWord id i m)).1 ∧
      (endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
          (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
          cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg cyclicWave)
          (pathWord id i m)).snd = (bgCurrent g ii half third k inv n (pathWord id i m)).2 := by
  have hiiR : (TrivSqZeroExt.inl ii : TrivSqZeroExt K K) * TrivSqZeroExt.inl ii = -1 := by
    have e := congrArg (TrivSqZeroExt.inlHom K K) hii
    rw [map_mul, map_neg, map_one] at e
    exact e
  have hhalfR : (2 : TrivSqZeroExt K K) * TrivSqZeroExt.inl half = 1 := by
    have e := congrArg (TrivSqZeroExt.inlHom K K) hhalf
    rw [map_mul, map_ofNat, map_one] at e
    exact e
  intro n
  induction n with
  | zero => intro i m hm _ hmn; omega
  | succ n ih =>
    intro i m hm hmh hmn
    by_cases h1 : m = 1
    · subst h1
      rw [bgCurrent_succ_single g ii half third k inv n _ (by rw [pathWord_length]),
        actual_endpoint_single]
      exact ⟨TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one⟩
    have hlen1 : (pathWord id i m).length ≠ 1 := by rw [pathWord_length]; exact h1
    rw [bgCurrent_succ_of_ne g ii half third k inv n _ hlen1]
    by_cases hodd : m % 2 = 1
    · -- proper odd arc, `3 ≤ m`
      have hm3 : 3 ≤ m := by omega
      set J := bgCurrent g ii half third k inv n with hJ
      have hblocks : ∀ p ∈ oddSplits (pathWord id i m), ∀ b ∈ p,
          (endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
            (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
            cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg
            cyclicWave) b).fst = (J b).1 ∧
          (endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
            (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
            cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg
            cyclicWave) b).snd = (J b).2 := by
        intro p hp b hb
        obtain ⟨hs, -, -, -⟩ := mem_oddSplits.mp hp
        have hlen := length_add_two_le_of_mem_oddSplits hp hb
        rw [pathWord_length] at hlen
        have hpos : 0 < b.length := List.length_pos_iff.mpr ((flatten_of_mem_splits hs).2 b hb)
        obtain ⟨s, hsb⟩ := arc_block_of_mem_splits hs hb
        rw [hsb]
        exact ih s b.length hpos (by omega) (by omega)
      have hbmI := blockMomentum_inl k (pathWord id i m)
      have hmapp : ∀ p : List (List (Fin h)),
          p.map (blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K))) =
            (p.map (blockMomentum k)).map fun Kv mu => TrivSqZeroExt.inl (Kv mu) := by
        intro p
        rw [List.map_map]
        apply List.map_congr_left
        intro u _
        exact blockMomentum_inl k u
      have hnegI : -blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K)) (pathWord id i m) =
          fun mu => TrivSqZeroExt.inl ((-blockMomentum k (pathWord id i m)) mu) := by
        rw [hbmI]
        funext mu
        simp [TrivSqZeroExt.inl_neg]
      have hsummand : ∀ p ∈ oddSplits (pathWord id i m),
          ((V0 (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K)) (TrivSqZeroExt.inl ii)
              (TrivSqZeroExt.inl half)
              (p.map (blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K))))
              (-blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K)) (pathWord id i m)) +
            TrivSqZeroExt.inr (1 : K) *
              V2 (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K)) (TrivSqZeroExt.inl ii)
                (TrivSqZeroExt.inl third)
                (p.map (blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K))))
                (-blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K)) (pathWord id i m))) *
            (p.map (endpointCoefficient (actualCayleyCurrent
              (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
              (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third)
              (TrivSqZeroExt.inr (1 : K)) cutoff
              (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg
              cyclicWave))).prod).fst =
            V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m)) *
              ((p.map J).map Prod.fst).prod ∧
          ((V0 (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K)) (TrivSqZeroExt.inl ii)
              (TrivSqZeroExt.inl half)
              (p.map (blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K))))
              (-blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K)) (pathWord id i m)) +
            TrivSqZeroExt.inr (1 : K) *
              V2 (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K)) (TrivSqZeroExt.inl ii)
                (TrivSqZeroExt.inl third)
                (p.map (blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K))))
                (-blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K)) (pathWord id i m))) *
            (p.map (endpointCoefficient (actualCayleyCurrent
              (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
              (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third)
              (TrivSqZeroExt.inr (1 : K)) cutoff
              (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg
              cyclicWave))).prod).snd =
            V2 g ii third (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m)) *
                ((p.map J).map Prod.fst).prod +
              V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m)) * leibniz (p.map J) := by
        intro p hp
        obtain ⟨hP1, hP2⟩ := dual_list_prod p _ J (hblocks p hp)
        rw [hmapp p, hnegI, V0_inl, V2_inl]
        constructor
        · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, zero_mul, add_zero, hP1]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_inr, smul_eq_mul, op_smul_eq_mul, zero_mul, mul_zero, one_mul,
            add_zero, zero_add, hP1, hP2]
          ring
      obtain ⟨hS0, hS2⟩ := dual_list_sum (oddSplits (pathWord id i m)) _
        (fun p => V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m)) *
          ((p.map J).map Prod.fst).prod)
        (fun p => V2 g ii third (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m)) *
            ((p.map J).map Prod.fst).prod +
          V0 g ii half (p.map (blockMomentum k)) (-blockMomentum k (pathWord id i m)) * leibniz (p.map J))
        hsummand
      have hBG := actual_arc_current_BG_equation (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
        (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
        hiiR hhalfR cutoff hcutoff (fun mu x => TrivSqZeroExt.inl (k mu x)) hreg i m hm3 hmh
      have hM : metricSquare (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
          (blockMomentum (fun mu x => (TrivSqZeroExt.inl (k mu x) : TrivSqZeroExt K K)) (pathWord id i m)) =
          TrivSqZeroExt.inl (metricSquare g (blockMomentum k (pathWord id i m))) := by
        rw [hbmI]
        exact metricSquare_inl g _
      have hinvI := hinv i m hm3 hmh hodd
      have e0 := congrArg TrivSqZeroExt.fst hBG
      have e2 := congrArg TrivSqZeroExt.snd hBG
      simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_neg, hM, TrivSqZeroExt.fst_inl] at e0
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_neg, hM, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, smul_eq_mul, smul_zero, add_zero] at e2
      have hf : metricSquare g (blockMomentum k (pathWord id i m)) *
          (endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
            (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
            cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg
            cyclicWave) (pathWord id i m)).fst = -bgSource0 g ii half k J (pathWord id i m) :=
        e0.trans (congrArg Neg.neg hS0)
      have hs : metricSquare g (blockMomentum k (pathWord id i m)) *
          (endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
            (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
            cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg
            cyclicWave) (pathWord id i m)).snd = -bgSource2 g ii half third k J (pathWord id i m) :=
        e2.trans (congrArg Neg.neg hS2)
      constructor
      · show _ = -(inv (pathWord id i m) * bgSource0 g ii half k J (pathWord id i m))
        linear_combination inv (pathWord id i m) * hf -
          (endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
            (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
            cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg
            cyclicWave) (pathWord id i m)).fst * hinvI
      · show _ = -(inv (pathWord id i m) * bgSource2 g ii half third k J (pathWord id i m))
        linear_combination inv (pathWord id i m) * hs -
          (endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
            (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
            cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg
            cyclicWave) (pathWord id i m)).snd * hinvI
    · -- even arc: both sides vanish
      have hz := endpointCoefficient_even_zero (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
        (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
        cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg hiiR hhalfR
        (pathWord id i m) (by rw [pathWord_length]; omega)
      have hnil := oddSplits_eq_nil_of_even (w := pathWord id i m) (by rw [pathWord_length]; omega)
      rw [hz]
      simp only [bgSource0, bgSource2, hnil, List.map_nil, List.sum_nil, mul_zero, neg_zero]
      exact ⟨TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero⟩

theorem actual_current_ordered_BG_dual {K : Type*} [CommRing K] (g : ι → ι → K) (ii half third : K)
    (hii : ii * ii = -1) (hhalf : 2 * half = 1) (cutoff : ℕ) (hcutoff : h ≤ cutoff)
    (k : ι → Fin h → K)
    (hreg : ∀ d, ProperPosition d → IsUnit (kineticChannel
      (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
      (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) d))
    (inv : List (Fin h) → K)
    (hinv : ∀ (i : Fin h) (m : ℕ), 3 ≤ m → m < h → m % 2 = 1 →
      metricSquare g (blockMomentum k (pathWord id i m)) * inv (pathWord id i m) = 1)
    (n : ℕ) (i : Fin h) (m : ℕ) (hm : 0 < m) (hmh : m < h) (hmn : m ≤ n) :
    endpointCoefficient (actualCayleyCurrent (fun a b => (TrivSqZeroExt.inl (g a b) : TrivSqZeroExt K K))
        (TrivSqZeroExt.inl ii) (TrivSqZeroExt.inl half) (TrivSqZeroExt.inl third) (TrivSqZeroExt.inr (1 : K))
        cutoff (fourierFrequency (TrivSqZeroExt.inl ii) (fun mu x => TrivSqZeroExt.inl (k mu x))) hreg cyclicWave)
        (pathWord id i m) =
      TrivSqZeroExt.inl (bgCurrent g ii half third k inv n (pathWord id i m)).1 +
        TrivSqZeroExt.inr (bgCurrent g ii half third k inv n (pathWord id i m)).2 := by
  obtain ⟨h1, h2⟩ := actual_current_ordered_BG g ii half third hii hhalf cutoff hcutoff k hreg inv hinv
    n i m hm hmh hmn
  ext
  · rw [h1]; simp
  · rw [h2]; simp

end Actual

end

end YMEYM.ActualArcOrderedBG20261015

