import YMEYM.BGSquarefreeRecursion20261008
import YMEYM.BGFiniteWordMass20261008
import YMEYM.FinitePairQuotient20261008

/-! The literal BG numerator has the SAME original squarefree proper-cluster
product as a presentation denominator. The root is amputated, and the second
word may be any Nat list. The uniform polynomial exists from the actual recursion,
not from an assumed amplitude identity or from point-dependent interpolation. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section
namespace YMEYM.BGActualPolynomialNumerator20261008
open scoped BigOperators
open MvPolynomial
open DiskPeriodBG BGProperIntervalProduct20261008 BGSquarefreeRecursion20261008
open ActualPeriodTransport20261007 ActualSubtreeClusters20261008 ActualClusterDivisors20261008
open ActualPeriodCommonDenominator20261008 BGCommonPairDictionary20261008 BGActualReference20261008
open BGFiniteWordMass20261008 BGRawPhase20261008

/-- A literal proper positional interval, with both endpoints retained. -/
def positionCluster (m : ℕ) (q : ℕ × ℕ) (hq : q ∈ pivs (m+2)) : ProperCluster m := by
  have hq := mem_pivs.mp hq
  refine ⟨⟨(⟨q.1,by omega⟩,⟨q.1+q.2-1,by omega⟩),by change q.1 < q.1+q.2-1; omega⟩,?_⟩
  change q.1 ≠ 0 ∨ q.1+q.2-1 ≠ m+1
  omega

def finiteSegment (m : ℕ) (q : ℕ × ℕ) (hq : q ∈ pivs (m+2)) : List (CommonPoint m) :=
  List.ofFn (fun i : Fin q.2 => ⟨q.1+i.val,by have h := mem_pivs.mp hq; omega⟩)

theorem finiteSegment_nodup (m : ℕ) (q : ℕ × ℕ) (hq : q ∈ pivs (m+2)) :
    (finiteSegment m q hq).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  apply Fin.ext
  have h := congrArg Fin.val h
  change q.1+i.val = q.1+j.val at h
  omega

theorem segment_domainWord (m : ℕ) (q : ℕ × ℕ) (hq : q ∈ pivs (m+2)) :
    seg (domainWord m) q = (finiteSegment m q hq).map finiteLabel := by
  have hq' := mem_pivs.mp hq
  apply List.ext_getElem
  · simp only [seg, domainWord, List.length_take, List.length_drop, List.length_range',
      finiteSegment, List.length_map, List.length_ofFn]
    omega
  · intro i hi hj
    simp only [seg, domainWord, List.getElem_take, List.getElem_drop, List.getElem_range',
      List.getElem_map, finiteSegment, List.getElem_ofFn, finiteLabel]
    omega

theorem finiteSegment_points (m : ℕ) (q : ℕ × ℕ) (hq : q ∈ pivs (m+2)) :
    (finiteSegment m q hq).toFinset = clusterPoints (positionCluster m q hq) := by
  ext a
  simp only [List.mem_toFinset, finiteSegment, List.mem_ofFn, clusterPoints_mem,
    positionCluster]
  constructor
  · rintro ⟨i, rfl⟩
    change q.1 ≤ q.1+i.val ∧ q.1+i.val ≤ q.1+q.2-1
    have hi := i.isLt
    omega
  · intro h
    have hq' := mem_pivs.mp hq
    refine ⟨⟨a.val-q.1,by omega⟩,?_⟩
    apply Fin.ext
    change q.1+(a.val-q.1) = a.val
    omega

theorem segment_mass_clusterSigma (m : ℕ) (q : ℕ × ℕ) (hq : q ∈ pivs (m+2))
    (s : CommonParameter m) :
    sA (bgTable s) (seg (domainWord m) q) = eval s (clusterSigma (positionCluster m q hq)) := by
  rw [segment_domainWord m q hq, sA_finite_word_mass s _ (finiteSegment_nodup m q hq),
    finiteSegment_points m q hq, clusterSigma_eval]
  rfl

/-- Exact identification of positional products with the original proper-cluster Δ. -/
theorem proper_interval_product_commonDenominator (m : ℕ) (s : CommonParameter m) :
    pden (sA (bgTable s)) (domainWord m) = eval s (commonDenominator m) := by
  classical
  rw [pden, show (domainWord m).length = m+2 by simp [domainWord], commonDenominator, map_prod]
  refine Finset.prod_bij (fun q hq => positionCluster m q hq) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro q hq q' hq' he
    have he1 := congrArg (fun I : ProperCluster m => I.val.val.1.val) he
    have he2 := congrArg (fun I : ProperCluster m => I.val.val.2.val) he
    have hq := mem_pivs.mp hq
    have hq' := mem_pivs.mp hq'
    apply Prod.ext <;> simp only [positionCluster] at he1 he2 <;> omega
  · intro I _
    let q := (I.val.val.1.val, I.val.val.2.val-I.val.val.1.val+1)
    have hq : q ∈ pivs (m+2) := by
      rw [mem_pivs]
      have ha := I.val.val.1.isLt
      have hb := I.val.val.2.isLt
      have hab := I.val.property
      have hp := I.property
      change I.val.val.1.val < I.val.val.2.val at hab
      dsimp [q]
      omega
    refine ⟨q,hq,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · rfl
    · have hab := I.val.property; change I.val.val.1.val < I.val.val.2.val at hab
      dsimp [positionCluster,q]
      omega
  · intro q hq
    exact segment_mass_clusterSigma m q hq s

theorem pden_apply {X K : Type*} [Field K] (s : X → ℕ → ℕ → K) (w : List ℕ) (x : X) :
    pden (massFamily s) w x = pden (sA (s x)) w := by
  simp only [pden, Finset.prod_apply, massFamily]

theorem proper_regular_of_pden_ne_zero {K : Type*} [Field K]
    (s : ℕ → ℕ → K) (A : List ℕ) (hden : pden (sA s) A ≠ 0) :
    BGIntervalLocality172.ProperIntervalRegular s A := by
  intro U hu h2 hlt
  obtain ⟨pre,post,heq⟩ := hu
  have hq : (pre.length,U.length) ∈ pivs A.length := by
    rw [mem_pivs]
    have hlen := congrArg List.length heq
    simp only [List.length_append] at hlen
    omega
  have h : sA s (seg A (pre.length,U.length)) ≠ 0 := by
    exact (Finset.prod_ne_zero_iff.mp hden) _ hq
  have hseg : seg A (pre.length,U.length) = U := by
    rw [← heq]
    simp [seg, List.append_assoc]
  simpa only [hseg] using h

abbrev RegularParameter (m : ℕ) := {s : CommonParameter m // eval s (commonDenominator m) ≠ 0}

def regularEvaluation (m : ℕ) : PairPolynomial m →+* (RegularParameter m → ℂ) :=
  RingHom.pi (fun s : RegularParameter m => eval s.val)

theorem regularEvaluation_apply {m : ℕ} (P : PairPolynomial m) (s : RegularParameter m) :
    regularEvaluation m P s = eval s.val P := rfl

theorem bgTable_polynomial_family_mem (m : ℕ) (i j : ℕ) :
    (fun s : RegularParameter m => bgTable s.val i j) ∈ (regularEvaluation m).range := by
  unfold bgTable positionTable commonCoupling
  split_ifs with hi hj hab hba
  · exact ⟨X ⟨(⟨i-1,hi⟩,⟨j-1,hj⟩),hab⟩,by funext s; simp [regularEvaluation]⟩
  · exact ⟨X ⟨(⟨j-1,hj⟩,⟨i-1,hi⟩),hba⟩,by funext s; simp [regularEvaluation]⟩
  all_goals exact ⟨0,by funext s; simp [regularEvaluation]⟩

/-- Uniform polynomial numerators for BOTH components and EVERY second word.
Regularity excludes only Δ=0; the complete root mass may vanish. -/
theorem literal_BG_polynomial_numerators (m : ℕ) (B : List ℕ) :
    ∃ N₀ N₂ : PairPolynomial m, ∀ s : CommonParameter m,
      eval s (commonDenominator m) ≠ 0 →
      eval s N₀ = (numer (bgTable s) (domainWord m) B).1 * eval s (commonDenominator m) ∧
      eval s N₂ = (numer (bgTable s) (domainWord m) B).2 * eval s (commonDenominator m) := by
  let ss := fun s : RegularParameter m => bgTable s.val
  have hr : ∀ s : RegularParameter m, BGIntervalLocality172.ProperIntervalRegular (ss s) (domainWord m) := by
    intro s
    apply proper_regular_of_pden_ne_zero
    rw [proper_interval_product_commonDenominator]
    exact s.property
  have hn := (literal_numer_current_cleared (regularEvaluation m).range ss
    (bgTable_polynomial_family_mem m) (domainWord m)).1 hr B
  obtain ⟨N₀,hN₀⟩ := hn.1
  obtain ⟨N₂,hN₂⟩ := hn.2
  refine ⟨N₀,N₂,?_⟩
  intro s hs
  have h0 := congrFun hN₀ ⟨s,hs⟩
  have h2 := congrFun hN₂ ⟨s,hs⟩
  simp only [regularEvaluation_apply, pden_apply, proper_interval_product_commonDenominator, ss] at h0 h2
  exact ⟨h0,h2⟩

/-- The actual signed, zeta-normalized reference has a genuine polynomial
numerator over the original Δ at each weight; weight one is the literal zero. -/
theorem raw_BG_polynomial_numerator_exists {m : ℕ} (Q : Equiv.Perm (CommonPoint m)) (w : Fin 3) :
    ∃ N : PairPolynomial m, ∀ s : CommonParameter m, eval s (commonDenominator m) ≠ 0 →
      eval s N = rawBGCoefficient s Q w * eval s (commonDenominator m) := by
  obtain ⟨N₀,N₂,hN⟩ := literal_BG_polynomial_numerators m (integrandWord Q)
  fin_cases w
  · refine ⟨C (rawPhase m) * N₀,?_⟩
    intro s hs
    simp only [rawBGCoefficient, rawBGPair]
    norm_num only
    simp only [ite_true, ite_false]
    rw [map_mul, eval_C, (hN s hs).1]
    ring
  · refine ⟨0,?_⟩
    intro s _
    simp only [rawBGCoefficient]
    norm_num
  · refine ⟨C (riemannZeta 2 * rawPhase m) * N₂,?_⟩
    intro s hs
    simp only [rawBGCoefficient, rawBGPair]
    norm_num only
    simp only [ite_false]
    rw [map_mul, eval_C, (hN s hs).2]
    ring

end YMEYM.BGActualPolynomialNumerator20261008
