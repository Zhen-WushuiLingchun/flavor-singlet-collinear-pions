import YMEYM.LinearDivisorCriterion255
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

set_option autoImplicit false

namespace PionProjection.SparseProducts

open MvPolynomial YMEYM.LinearDivisorCriterion255
open scoped BigOperators

noncomputable section

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

abbrev Poly (σ : Type*) := MvPolynomial σ ℚ

def IsLinear (p : Poly σ) : Prop := p.totalDegree ≤ 1 ∧ constantCoeff p = 0

def generators (s : Finset ι) (d : ℕ) (ℓ : ι → Poly σ) : Set (Poly σ) :=
  {p | ∃ T : Finset ι, T ⊆ s ∧ T.card = d ∧ p = ∏ i ∈ T, ℓ i}

def products (s : Finset ι) (d : ℕ) (ℓ : ι → Poly σ) : Submodule ℚ (Poly σ) :=
  Submodule.span ℚ (generators s d ℓ)

def SparseAt (s : Finset ι) (d : ℕ) (ℓ : ι → Poly σ) (x : σ → ℚ) : Prop :=
  ∃ T : Finset ι, T ⊆ s ∧ T.card < d ∧ ∀ i ∈ s, i ∉ T → MvPolynomial.eval x (ℓ i) = 0

def VanishesSparse (s : Finset ι) (d : ℕ) (ℓ : ι → Poly σ) (p : Poly σ) : Prop :=
  ∀ x : σ → ℚ, SparseAt s d ℓ x → MvPolynomial.eval x p = 0

omit [Fintype σ] [DecidableEq σ] [DecidableEq ι] in
private theorem products_mono {s t : Finset ι} {d : ℕ} {ℓ : ι → Poly σ} (h : s ⊆ t) :
    products s d ℓ ≤ products t d ℓ := by
  apply Submodule.span_mono
  rintro _ ⟨T, hT, hd, rfl⟩
  exact ⟨T, hT.trans h, hd, rfl⟩

omit [Fintype σ] [DecidableEq σ] [DecidableEq ι] in
private theorem products_map (s : Finset ι) (d : ℕ) (ℓ : ι → Poly σ) (φ : Poly σ →ₐ[ℚ] Poly σ) :
    (products s d ℓ).map φ.toLinearMap = products s d (fun j => φ (ℓ j)) := by
  rw [products, products, Submodule.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨T, hT, hd, rfl⟩, rfl⟩
    exact ⟨T, hT, hd, map_prod φ _ _⟩
  · rintro ⟨T, hT, hd, rfl⟩
    exact ⟨_, ⟨T, hT, hd, rfl⟩, map_prod φ _ _⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem products_mul_insert {s : Finset ι} {d : ℕ} {ℓ : ι → Poly σ} (i : ι) (hi : i ∉ s)
    {p : Poly σ} (hp : p ∈ products s d ℓ) : ℓ i * p ∈ products (insert i s) (d + 1) ℓ := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨T, hT, hd, rfl⟩ := hp
    have hiT : i ∉ T := fun h => hi (hT h)
    apply Submodule.subset_span
    refine ⟨insert i T, Finset.insert_subset_insert i hT, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiT, hd]
    · rw [Finset.prod_insert hiT]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact (products _ _ _).add_mem hx hy
  | smul c x _ hx =>
    have h : ℓ i * (c • x) = c • (ℓ i * x) := by rw [Algebra.mul_smul_comm]
    rw [h]
    exact (products _ _ _).smul_mem c hx

omit [Fintype σ] [DecidableEq σ] [DecidableEq ι] in
private theorem products_degree {s : Finset ι} {d : ℕ} {ℓ : ι → Poly σ}
    (hℓ : ∀ i ∈ s, IsLinear (ℓ i)) {p : Poly σ} (hp : p ∈ products s d ℓ) : p.totalDegree ≤ d := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨T, hT, hd, rfl⟩ := hp
    refine (totalDegree_finsetProd T _).trans ?_
    calc
      ∑ i ∈ T, (ℓ i).totalDegree ≤ ∑ _i ∈ T, 1 := Finset.sum_le_sum fun i hi => (hℓ i (hT hi)).1
      _ = d := by simp [hd]
  | zero => simp
  | add x y _ _ hx hy => exact (totalDegree_add x y).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [smul_eq_C_mul]
    exact (totalDegree_mul _ _).trans (by simpa using hx)

omit [Fintype σ] [DecidableEq σ] [DecidableEq ι] in
private theorem products_vanish {s : Finset ι} {d : ℕ} {ℓ : ι → Poly σ}
    {p : Poly σ} (hp : p ∈ products s d ℓ) : VanishesSparse s d ℓ p := by
  rintro x ⟨T, _hT, hcard, hzero⟩
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨U, hU, hd, rfl⟩ := hp
    have hnot : ¬ U ⊆ T := fun h => (not_le_of_gt (hd ▸ hcard)) (Finset.card_le_card h)
    obtain ⟨j, hj, hjT⟩ := Finset.not_subset.mp hnot
    rw [map_prod]
    exact Finset.prod_eq_zero hj (hzero j (hU hj) hjT)
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c q _ hq => simp [smul_eq_C_mul, hq]

omit [Fintype σ] [DecidableEq σ] in
private theorem aeval_degree {p : Poly σ} {g : σ → Poly σ} (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd m.support _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (m i)).trans ?_) (le_totalDegree hm)
  simpa using Nat.mul_le_mul_left (m i) (hg i)

private theorem retr_linear (c : σ → ℚ) (v : σ) (i : σ) : IsLinear (retr c v i) := by
  unfold retr
  apply lin_sub (lin_X i)
  split
  · exact lin_C_mul _ ⟨totalDegree_linForm_le c, constantCoeff_linForm c⟩
  · exact lin_zero

private theorem retr_fixed (c : σ → ℚ) (v : σ) (x : σ → ℚ)
    (hx : MvPolynomial.eval x (linForm c) = 0) : retrPt c v x = x := by
  funext i
  simp only [retrPt, retr, map_sub, eval_X]
  split <;> simp [hx]

private theorem line_eval (x y : σ → ℚ) (p : Poly σ) (a : ℚ) :
    Polynomial.eval a (MvPolynomial.aeval
      (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) p) =
    MvPolynomial.eval (fun i => x i + a * y i) p := by
  have h := MvPolynomial.comp_aeval_apply
    (f := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i))
    (Polynomial.aeval (R := ℚ) a) p
  rw [Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  simp only [MvPolynomial.aeval_eq_eval, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

private theorem eval_linear_line (x y : σ → ℚ) (p : Poly σ) (hp : IsLinear p) (a : ℚ) :
    MvPolynomial.eval (fun i => x i + a * y i) p =
      MvPolynomial.eval x p + a * MvPolynomial.eval y p := by
  rw [← line_eval, line_affine p hp.1 hp.2]
  simp only [MvPolynomial.aeval_eq_eval, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

theorem line_vanish (x y : σ → ℚ) (p : Poly σ) (bad : Finset ℚ)
    (h : ∀ a ∉ bad, MvPolynomial.eval (fun i => x i + a * y i) p = 0) :
    MvPolynomial.eval x p = 0 := by
  let q := MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) p
  have hq : q = 0 := by
    by_contra hn
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (bad ∪ q.roots.toFinset)
    have hb : a ∉ bad := fun h => ha (Finset.mem_union_left _ h)
    have hz : q.eval a = 0 := (line_eval x y p a).trans (h a hb)
    exact ha (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hz)))
  have hz : q.eval 0 = MvPolynomial.eval x p := by simpa only [zero_mul, add_zero] using line_eval x y p 0
  rw [hq, Polynomial.eval_zero] at hz
  exact hz.symm

/-- Restriction to one charge hyperplane, followed by lifting the spanning products. -/
private theorem split_products {s : Finset ι} {i : ι} {ℓ : ι → Poly σ} {d : ℕ}
    (hi : i ∉ s) (hlinear : ∀ j ∈ insert i s, IsLinear (ℓ j)) (hne : ℓ i ≠ 0)
    {p : Poly σ} (hdeg : p.totalDegree ≤ d + 1) (hp : VanishesSparse (insert i s) (d + 1) ℓ p)
    (hspan : ∀ (c : σ → ℚ) (v : σ), c v ≠ 0 → ℓ i = linForm c →
      (psi c v p).totalDegree ≤ d + 1 → VanishesSparse s (d + 1) (fun j => psi c v (ℓ j)) (psi c v p) →
      psi c v p ∈ products s (d + 1) (fun j => psi c v (ℓ j))) :
    ∃ A : Poly σ, A ∈ products s (d + 1) ℓ ∧ ∃ Q : Poly σ, p = A + ℓ i * Q ∧ Q.totalDegree ≤ d := by
  have hli := hlinear i (Finset.mem_insert_self i s)
  obtain ⟨c, v, hc, hci⟩ := exists_linForm (ℓ i) hli.1 hli.2 hne
  have hrest : VanishesSparse s (d + 1) (fun j => psi c v (ℓ j)) (psi c v p) := by
    rintro x ⟨T, hT, hdT, hx⟩
    rw [eval_psi]
    apply hp
    refine ⟨T, hT.trans (Finset.subset_insert i s), hdT, ?_⟩
    intro j hj hjT
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hci]
      exact eval_retrPt_linForm c v hc x
    · rw [← eval_psi]
      exact hx j hj hjT
  have hD : (psi c v p).totalDegree ≤ d + 1 :=
    (aeval_degree (p := p) (g := retr c v) fun i => (retr_linear c v i).1).trans hdeg
  have hs := hspan c v hc hci hD hrest
  rw [← products_map s (d + 1) ℓ (psi c v)] at hs
  obtain ⟨A, hA, hmap⟩ := Submodule.mem_map.mp hs
  change psi c v A = psi c v p at hmap
  have hdiv : ℓ i ∣ p - A := by
    rw [hci, dvd_iff_psi_eq_zero c v hc, map_sub, ← hmap, sub_self]
  obtain ⟨Q, hQ⟩ := hdiv
  refine ⟨A, hA, Q, ?_, ?_⟩
  · rw [← hQ]
    ring
  · by_cases hq : Q = 0
    · simp [hq]
    have hAdeg := products_degree (fun j hj => hlinear j (Finset.mem_insert_of_mem hj)) hA
    have hD' := (totalDegree_sub p A).trans (max_le hdeg hAdeg)
    rw [hQ, totalDegree_mul_of_isDomain hne hq] at hD'
    have hli_deg : (ℓ i).totalDegree = 1 := by
      by_contra hn
      have h0 : (ℓ i).totalDegree = 0 := by have := hli.1; omega
      have heq : ℓ i = C (constantCoeff (ℓ i)) := totalDegree_eq_zero_iff_eq_C.mp h0
      exact hne (heq.trans (by rw [hli.2, map_zero]))
    omega

private theorem quotient_vanish {s : Finset ι} {i : ι} {ℓ : ι → Poly σ} {d : ℕ} (hi : i ∉ s)
    (hlinear : ∀ j ∈ insert i s, IsLinear (ℓ j)) {p A Q : Poly σ}
    (hp : VanishesSparse (insert i s) (d + 1) ℓ p) (hA : A ∈ products s (d + 1) ℓ)
    (hQ : p = A + ℓ i * Q)
    (direction : ∀ T : Finset ι, T ⊆ s → T.card < d →
      ∃ U : Finset ι, T ⊆ U ∧ U ⊆ s ∧ U.card < d ∧ ∃ y : σ → ℚ,
        MvPolynomial.eval y (ℓ i) ≠ 0 ∧ ∀ j ∈ s, j ∉ U → MvPolynomial.eval y (ℓ j) = 0) :
     VanishesSparse s d ℓ Q := by
  rintro x ⟨T, hT, hcard, hx⟩
  obtain ⟨U, hTU, hU, hcardU, y, hyi, hy⟩ := direction T hT hcard
  let bad := -(MvPolynomial.eval x (ℓ i)) / MvPolynomial.eval y (ℓ i)
  apply line_vanish x y Q {bad}
  intro a ha
  let z (k : σ) := x k + a * y k
  have hz : SparseAt (insert i s) (d + 1) ℓ z := by
    refine ⟨insert i U, Finset.insert_subset_insert i hU, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hi (hU h))]
      omega
    · intro j hj hjU
      have hjs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left
        (fun h => hjU (h ▸ Finset.mem_insert_self i U))
      have hju : j ∉ U := fun h => hjU (Finset.mem_insert_of_mem h)
      rw [eval_linear_line x y (ℓ j) (hlinear j hj), hx j hjs (fun h => hju (hTU h)),
        hy j hjs hju, mul_zero, zero_add]
  have hzi : MvPolynomial.eval z (ℓ i) ≠ 0 := by
    intro h0
    rw [eval_linear_line x y (ℓ i) (hlinear i (Finset.mem_insert_self i s))] at h0
    apply ha
    rw [Finset.mem_singleton, eq_div_iff hyi]
    linarith
  have hAp := products_mono (Finset.subset_insert i s) hA
  have hv := hp z hz
  rw [hQ, map_add, map_mul, products_vanish hAp z hz, zero_add] at hv
  exact (mul_eq_zero.mp hv).resolve_left hzi

private theorem restrict_linear (s : Finset ι) (i : ι) (ℓ : ι → Poly σ)
    (h : ∀ j ∈ insert i s, IsLinear (ℓ j)) (c : σ → ℚ) (v : σ) :
    ∀ j ∈ s, IsLinear (psi c v (ℓ j)) := by
  intro j hj
  obtain ⟨hdeg, hconst⟩ := h j (Finset.mem_insert_of_mem hj)
  exact lin_bind (retr c v) (retr_linear c v) (ℓ j) hdeg hconst

omit [Fintype σ] [DecidableEq σ] [DecidableEq ι] in
private theorem degree_zero_mem (s : Finset ι) (ℓ : ι → Poly σ) (p : Poly σ)
    (hp : p.totalDegree ≤ 0) : p ∈ products s 0 ℓ := by
  have h1 : (1 : Poly σ) ∈ products s 0 ℓ := Submodule.subset_span ⟨∅, by simp, by simp, by simp⟩
  have h : p = C (constantCoeff p) := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
  rw [h]
  simpa [smul_eq_C_mul] using (products s 0 ℓ).smul_mem (constantCoeff p) h1

private def IndependentOn (s : Finset ι) (ℓ : ι → Poly σ) : Prop :=
  ∀ t : ι → ℚ, ∃ x : σ → ℚ, ∀ j ∈ s, MvPolynomial.eval x (ℓ j) = t j

private theorem independent_products (s : Finset ι) :
    ∀ (d : ℕ) (ℓ : ι → Poly σ) (p : Poly σ),
      (∀ j ∈ s, IsLinear (ℓ j)) → IndependentOn s ℓ →
      p.totalDegree ≤ d → VanishesSparse s d ℓ p → p ∈ products s d ℓ := by
  induction s using Finset.induction_on with
  | empty =>
    intro d ℓ p _ _ hdeg hp
    cases d with
    | zero => exact degree_zero_mem _ _ _ hdeg
    | succ d =>
      have hz : p = 0 := MvPolynomial.funext fun x => by
        simpa using hp x ⟨∅, by simp, by simp, by simp⟩
      rw [hz]
      exact Submodule.zero_mem _
  | @insert i s hi ih =>
    intro d ℓ p hlinear hsurj hdeg hp
    cases d with
    | zero => exact degree_zero_mem _ _ _ hdeg
    | succ d =>
      have hmem := Finset.mem_insert_self i s
      have hne : ℓ i ≠ 0 := by
        obtain ⟨x, hx⟩ := hsurj (fun _ => 1)
        intro hz
        simpa [hz] using hx i hmem
      have hproject (c : σ → ℚ) (v : σ) (_hc : c v ≠ 0) (hci : ℓ i = linForm c)
          (hd : (psi c v p).totalDegree ≤ d + 1)
          (hsp : VanishesSparse s (d + 1) (fun j => psi c v (ℓ j)) (psi c v p)) :
          psi c v p ∈ products s (d + 1) (fun j => psi c v (ℓ j)) := by
        refine ih (d+1) _ _ (restrict_linear s i ℓ hlinear c v) ?_ hd hsp
        intro t
        obtain ⟨x, hx⟩ := hsurj (fun j => if j = i then 0 else t j)
        have hz : MvPolynomial.eval x (linForm c) = 0 := by simpa [hci] using hx i hmem
        refine ⟨x, fun j hj => ?_⟩
        rw [eval_psi, retr_fixed c v x hz]
        simpa [show j ≠ i from fun h => hi (h ▸ hj)] using hx j (Finset.mem_insert_of_mem hj)
      obtain ⟨A, hA, Q, hQ, hdQ⟩ := split_products hi hlinear hne hdeg hp hproject
      have hQs : VanishesSparse s d ℓ Q := by
        apply quotient_vanish hi hlinear hp hA hQ
        intro T hT hcard
        obtain ⟨y, hy⟩ := hsurj (fun j => if j = i then 1 else 0)
        refine ⟨T, Finset.Subset.refl T, hT, hcard, y, ?_, ?_⟩
        · simp [hy i hmem]
        · intro j hj _
          simpa [show j ≠ i from fun h => hi (h ▸ hj)] using hy j (Finset.mem_insert_of_mem hj)
      have hQspan := ih d ℓ Q (fun j hj => hlinear j (Finset.mem_insert_of_mem hj))
        (fun t => by obtain ⟨x, hx⟩ := hsurj t; exact ⟨x, fun j hj => hx j (Finset.mem_insert_of_mem hj)⟩)
        hdQ hQs
      rw [hQ]
      exact (products _ _ _).add_mem (products_mono (Finset.subset_insert i s) hA)
        (products_mul_insert i hi hQspan)

def BalancedOn (s : Finset ι) (ℓ : ι → Poly σ) : Prop :=
  (∑ j ∈ s, ℓ j) = 0 ∧
    ∀ t : ι → ℚ, (∑ j ∈ s, t j) = 0 → ∃ x : σ → ℚ, ∀ j ∈ s, MvPolynomial.eval x (ℓ j) = t j

omit [Fintype σ] [DecidableEq σ] in
private theorem balanced_direction {s : Finset ι} {i : ι} {ℓ : ι → Poly σ} (hi : i ∉ s)
    (hs : s.Nonempty) (hbal : BalancedOn (insert i s) ℓ) :
    ∀ T : Finset ι, T ⊆ s → T.card < 3 →
      ∃ U : Finset ι, T ⊆ U ∧ U ⊆ s ∧ U.card < 3 ∧ ∃ y : σ → ℚ,
        MvPolynomial.eval y (ℓ i) ≠ 0 ∧ ∀ j ∈ s, j ∉ U → MvPolynomial.eval y (ℓ j) = 0 := by
  intro T hT hcard
  have huv : ∃ U : Finset ι, T ⊆ U ∧ U ⊆ s ∧ U.card < 3 ∧ U.Nonempty := by
    by_cases h : T.Nonempty
    · exact ⟨T, Finset.Subset.refl T, hT, hcard, h⟩
    · obtain ⟨j, hj⟩ := hs
      have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      exact ⟨{j}, by simp [hz], Finset.singleton_subset_iff.mpr hj, by simp, by simp⟩
  obtain ⟨U, hTU, hU, hcardU, j, hj⟩ := huv
  let t (k : ι) : ℚ := (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hmemI := Finset.mem_insert_self i s
  have hmemJ : j ∈ insert i s := Finset.mem_insert_of_mem (hU hj)
  have ht : ∑ k ∈ insert i s, t k = 0 := by simp [t, Finset.sum_sub_distrib, hmemJ]
  have hij : i ≠ j := fun h => hi (h ▸ hU hj)
  obtain ⟨y, hy⟩ := hbal.2 t ht
  refine ⟨U, hTU, hU, hcardU, y, ?_, ?_⟩
  · simp [hy i hmemI, t, hij]
  · intro k hk hkU
    have hki : k ≠ i := fun h => hi (h ▸ hk)
    have hkj : k ≠ j := fun h => hkU (h ▸ hj)
    simp [hy k (Finset.mem_insert_of_mem hk), t, hki, hkj]

/-- The minimum-degree ideal of the three-supported loci on a charge-sum hyperplane. -/
theorem balanced_quartic_products (s : Finset ι) :
    ∀ (ℓ : ι → Poly σ) (p : Poly σ), (∀ j ∈ s, IsLinear (ℓ j)) →
      BalancedOn s ℓ → p.totalDegree ≤ 4 → VanishesSparse s 4 ℓ p → p ∈ products s 4 ℓ := by
  induction s using Finset.induction_on with
  | empty =>
    intro ℓ p _ _ _ hp
    have hz : p = 0 := MvPolynomial.funext fun x => by
      simpa using hp x ⟨∅, by simp, by simp, by simp⟩
    rw [hz]
    exact Submodule.zero_mem _
  | @insert i s hi ih =>
    intro ℓ p hlinear hbal hd hp
    by_cases hs : s.Nonempty
    · have hdir := balanced_direction hi hs hbal
      have hne : ℓ i ≠ 0 := by
        obtain ⟨_, _, _, _, y, hy, _⟩ := hdir ∅ (by simp) (by simp)
        intro h0
        exact hy (by rw [h0, map_zero])
      have hproject (c : σ → ℚ) (v : σ) (hc : c v ≠ 0) (hci : ℓ i = linForm c)
          (hd : (psi c v p).totalDegree ≤ 4)
          (hsp : VanishesSparse s 4 (fun j => psi c v (ℓ j)) (psi c v p)) :
          psi c v p ∈ products s 4 (fun j => psi c v (ℓ j)) := by
        refine ih _ _ (restrict_linear s i ℓ hlinear c v) ⟨?_, ?_⟩ hd hsp
        · have h := congrArg (psi c v) hbal.1
          simpa only [Finset.sum_insert hi, map_add, map_sum, hci, psi_linForm c v hc, zero_add,
            map_zero] using h
        · intro t ht
          let u (j : ι) := if j = i then 0 else t j
          have hu : ∑ j ∈ insert i s, u j = 0 := by
            rw [Finset.sum_insert hi]
            have heq : ∑ j ∈ s, u j = ∑ j ∈ s, t j := by
              apply Finset.sum_congr rfl
              intro j hj
              have hji : j ≠ i := fun h => hi (h ▸ hj)
              simp [u, hji]
            rw [heq, ht]
            simp [u]
          obtain ⟨x, hx⟩ := hbal.2 u hu
          have hxi : MvPolynomial.eval x (linForm c) = 0 := by
            simpa [u, hci] using hx i (Finset.mem_insert_self i s)
          refine ⟨x, fun j hj => ?_⟩
          rw [eval_psi, retr_fixed c v x hxi]
          simpa [u, show j ≠ i from fun h => hi (h ▸ hj)] using hx j (Finset.mem_insert_of_mem hj)
      obtain ⟨A, hA, Q, hQ, hdQ⟩ := split_products hi hlinear hne (d := 3) hd hp hproject
      have hQs : VanishesSparse s 3 ℓ Q := quotient_vanish hi hlinear hp hA hQ hdir
      have hind : IndependentOn s ℓ := by
        intro t
        let u (j : ι) := if j = i then -(∑ k ∈ s, t k) else t j
        have heq : ∑ j ∈ s, u j = ∑ j ∈ s, t j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [u, hji]
        have hu : ∑ j ∈ insert i s, u j = 0 := by
          rw [Finset.sum_insert hi, heq]
          simp [u]
        obtain ⟨x, hx⟩ := hbal.2 u hu
        refine ⟨x, fun j hj => ?_⟩
        simpa [u, show j ≠ i from fun h => hi (h ▸ hj)] using hx j (Finset.mem_insert_of_mem hj)
      have hQspan := independent_products s 3 ℓ Q
        (fun j hj => hlinear j (Finset.mem_insert_of_mem hj)) hind hdQ hQs
      rw [hQ]
      exact (products _ _ _).add_mem (products_mono (Finset.subset_insert i s) hA)
        (products_mul_insert i hi hQspan)
    · have hz : p = 0 := MvPolynomial.funext fun x => by
        have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have hc : (insert i s).card < 4 := by simp [hs0]
        simpa using hp x ⟨insert i s, Finset.Subset.refl _, hc, fun _ hj hn => (hn hj).elim⟩
      rw [hz]
      exact Submodule.zero_mem _

theorem products_coeff {s : Finset ι} {d : ℕ} {ℓ : ι → Poly σ} {p : Poly σ}
    (hp : p ∈ products s d ℓ) :
    ∃ c : Finset ι → ℚ, p = ∑ T ∈ s.powersetCard d, C (c T) * ∏ i ∈ T, ℓ i := by
  classical
  let G (T : ↥(s.powersetCard d)) : Poly σ := ∏ i ∈ T.val, ℓ i
  have heq : generators s d ℓ = Set.range G := by
    ext f
    constructor
    · rintro ⟨T, hT, hd, rfl⟩
      exact ⟨⟨T, Finset.mem_powersetCard.mpr ⟨hT, hd⟩⟩, rfl⟩
    · rintro ⟨⟨T, hT⟩, rfl⟩
      exact ⟨T, (Finset.mem_powersetCard.mp hT).1, (Finset.mem_powersetCard.mp hT).2, rfl⟩
  rw [products, heq] at hp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hp
  let c (T : Finset ι) : ℚ := if h : T ∈ s.powersetCard d then a ⟨T, h⟩ else 0
  refine ⟨c, ha.symm.trans ?_⟩
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro T _
  change a T • G T = C (c T.val) * G T
  have hc : c T.val = a T := dif_pos T.property
  rw [hc, smul_eq_C_mul]

end
end PionProjection.SparseProducts
