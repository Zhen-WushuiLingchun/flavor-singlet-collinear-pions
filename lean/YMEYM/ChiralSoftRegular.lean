import YMEYM.ChiralBridge
import YMEYM.ChiralDegree
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Singlet soft order on a recoiling regular formal path

Hard momenta are arbitrary power series, so they may recoil as the singlet
becomes soft. Only the original proper odd channel norms must be nonzero.
Induction on the actual Cayley recursion proves that every hard current is
a power series. The source then has an explicit fourth-order soft factor.
No fixed-hard-momentum restriction or assumed current regularity is used.

The statement concerns formal Laurent expansions. It does not construct an
analytic on-shell recoil chart or derive the separate disk double-soft theorem.
Paper v1.14: `eq:alln-action` and the singlet soft condition in the uniqueness proof.
-/

namespace YMEYM.ChiralSoftRegular

noncomputable section

open CayleyTrees ChiralAction

variable {K : Type*} [Field K]

def inclusion : PowerSeries K →+* LaurentSeries K := HahnSeries.ofPowerSeries ℤ K

def regular : Subring (LaurentSeries K) := (inclusion (K:=K)).range

theorem regular_constant (c : K) : inclusion (PowerSeries.C c) ∈ regular (K:=K) :=
  RingHom.mem_range_self _ _

theorem regular_inverse (d : PowerSeries K) (hd : PowerSeries.constantCoeff d ≠ 0) :
    (inclusion d)⁻¹ ∈ regular (K:=K) := by
  apply RingHom.mem_range.mpr
  refine ⟨d⁻¹, ?_⟩
  have hmul : inclusion d * inclusion (d⁻¹) = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel d hd, map_one]
  exact eq_inv_of_mul_eq_one_right hmul

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def lift (v : ι → PowerSeries K) : ι → LaurentSeries K := fun i => inclusion (v i)

def atZero (v : ι → PowerSeries K) : ι → K := fun i => PowerSeries.constantCoeff (v i)

def metric (G : Matrix ι ι K) : LinearMap.BilinForm (LaurentSeries K) (ι → LaurentSeries K) :=
  Matrix.toBilin' (G.map fun x => inclusion (PowerSeries.C x))

def seriesMetric (G : Matrix ι ι K) : LinearMap.BilinForm (PowerSeries K) (ι → PowerSeries K) :=
  Matrix.toBilin' (G.map PowerSeries.C)

omit [Fintype ι] [DecidableEq ι] in
theorem lift_sum (w : List (ι → PowerSeries K)) : (w.map lift).sum = lift w.sum := by
  induction w with
  | nil => ext i; simp [lift]
  | cons v w ih => ext i; simp [ih, lift]

omit [Fintype ι] [DecidableEq ι] in
theorem zero_sum (w : List (ι → PowerSeries K)) : (w.map atZero).sum = atZero w.sum := by
  induction w with
  | nil => ext i; simp [atZero]
  | cons v w ih => ext i; simp [ih, atZero]

theorem metric_lift (G : Matrix ι ι K) (u v : ι → PowerSeries K) :
    metric G (lift u) (lift v) = inclusion (seriesMetric G u v) := by
  simp [metric, seriesMetric, Matrix.toBilin'_apply, lift]

theorem metric_zero (G : Matrix ι ι K) (u v : ι → PowerSeries K) :
    PowerSeries.constantCoeff (seriesMetric G u v) = Matrix.toBilin' G (atZero u) (atZero v) := by
  simp [seriesMetric, Matrix.toBilin'_apply, atZero]

theorem prop_lift (G : Matrix ι ι K) (w : List (ι → PowerSeries K)) :
    prop (metric G) (w.map lift) = inclusion (seriesMetric G w.sum w.sum) := by
  simp only [prop, total, lift_sum, metric_lift]

omit [Fintype ι] [DecidableEq ι] in
theorem oddSum_lift (p : List (List (ι → PowerSeries K))) :
    oddSum (p.map (List.map lift)) = lift (oddSum p) := by
  rw [oddSum, oddSum, alt_map, ← List.map_flatten, lift_sum]

theorem vertex_regular (G : Matrix ι ι K) (p : List (List (ι → PowerSeries K))) :
    vertex (metric G) (p.map (List.map lift)) ∈ regular (K:=K) := by
  apply RingHom.mem_range.mpr
  refine ⟨(-1)^((p.length-1)/2)*seriesMetric G (oddSum p) (oddSum p), ?_⟩
  simp only [vertex, List.length_map, oddSum_lift, metric_lift, map_mul, map_pow, map_neg, map_one]

/-- The channel hypotheses are values of original momenta, at the soft endpoint. -/
def RegularChannels (G : Matrix ι ι K) (w : List (ι → PowerSeries K)) (L : ℕ) : Prop :=
  ∀ b : List (ι → PowerSeries K), b.Sublist w → 3 ≤ b.length → b.length ≤ L → Odd b.length →
    Matrix.toBilin' G (b.map atZero).sum (b.map atZero).sum ≠ 0

theorem numerator_regular_of_children (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hc : ∀ p ∈ oddSplits w, ∀ b ∈ p, curr (metric G) (b.map lift) ∈ regular (K:=K)) :
    numer (metric G) (w.map lift) ∈ regular (K:=K) := by
  rw [numer_eq, oddSplits_map, List.map_map]
  apply (regular (K:=K)).list_sum_mem
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  apply (regular (K:=K)).mul_mem (vertex_regular G p)
  rw [List.map_map]
  apply (regular (K:=K)).list_prod_mem
  intro y hy
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact hc p hp b hb

/-- All word lengths: the actual hard current contains no negative soft powers. -/
theorem current_regular (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (hr : RegularChannels G w w.length) :
    curr (metric G) (w.map lift) ∈ regular (K:=K) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length=1
    · rw [curr_eq, if_pos (by simpa using h1)]
      exact (regular (K:=K)).one_mem
    by_cases he : w.length%2=0
    · rw [curr_of_length_ne_one _ (by simpa using h1), numer_of_even _ (by simpa using he)]
      simp
    have hodd : Odd w.length := Nat.odd_iff.mpr (by omega)
    have h3 : 3 ≤ w.length := by omega
    have hnum : numer (metric G) (w.map lift) ∈ regular (K:=K) := by
      apply numerator_regular_of_children G w
      intro p hp b hb
      apply ih b.length (by have := length_lt_of_mem_oddSplits hp hb; omega) b
      · intro c hc hc3 hcl hco
        apply hr c (hc.trans (CayleyDegree.block_sublist hp hb)) hc3
        · have := length_lt_of_mem_oddSplits hp hb
          omega
        · exact hco
      · rfl
    have hd : PowerSeries.constantCoeff (seriesMetric G w.sum w.sum) ≠ 0 := by
      simpa only [metric_zero, zero_sum] using hr w (List.Sublist.refl w) h3 le_rfl hodd
    rw [curr_of_length_ne_one _ (by simpa using h1), div_eq_mul_inv, prop_lift]
    exact (regular (K:=K)).mul_mem ((regular (K:=K)).neg_mem hnum) (regular_inverse _ hd)

theorem vertex_value_regular (n : ℕ) (t : Fin n → LaurentSeries K)
    (ht : ∀ i, t i ∈ regular (K:=K)) : Vphi n t ∈ regular (K:=K) := by
  have hc : ((-1:LaurentSeries K)^(n/2-2)/12) ∈ regular (K:=K) := by
    have h := regular_constant ((-1:K)^(n/2-2)/12)
    change ((inclusion (K:=K)).comp PowerSeries.C) ((-1:K)^(n/2-2)/12) ∈ regular at h
    simpa only [map_div₀, map_pow, map_neg, map_one, map_ofNat] using h
  apply (regular (K:=K)).mul_mem hc
  apply (regular (K:=K)).sum_mem
  intro p _
  exact (regular (K:=K)).mul_mem
    ((regular (K:=K)).mul_mem ((regular (K:=K)).mul_mem (ht p.1) (ht p.2.1)) (ht p.2.2.1))
    (ht p.2.2.2)

theorem charge_regular (G : Matrix ι ι K) (P : ι → PowerSeries K) (b : List (ι → PowerSeries K)) :
    tBlock (metric G) (lift P) (b.map lift) ∈ regular (K:=K) := by
  apply RingHom.mem_range.mpr
  refine ⟨2*seriesMetric G b.sum P, ?_⟩
  simp only [tBlock, total, lift_sum, metric_lift, map_mul, map_ofNat]

def CyclicRegularChannels (G : Matrix ι ι K) (w : List (ι → PowerSeries K)) : Prop :=
  ∀ j < w.length, RegularChannels G (w.rotate j) (w.length-3)

theorem treeSum_regular (G : Matrix ι ι K) (P : ι → PowerSeries K)
    (w : List (ι → PowerSeries K)) (hr : CyclicRegularChannels G w) :
    treeSum (metric G) (lift P) (w.map lift) ∈ regular (K:=K) := by
  unfold treeSum
  rw [List.length_map]
  apply (regular (K:=K)).list_sum_mem
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  rw [← List.map_rotate, srcSplits_map, List.map_map]
  apply (regular (K:=K)).list_sum_mem
  intro y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
  have hc : ((p.map fun b => curr (metric G) (b.map lift)).prod) ∈ regular (K:=K) := by
    apply (regular (K:=K)).list_prod_mem
    intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    apply current_regular G b
    intro c hcb h3 hcl hodd
    apply hr j (List.mem_range.mp hj) c (hcb.trans (ChiralDegree.source_block_sublist hp hb)) h3
    · have hlen := ChiralDegree.source_block_length hp hb
      simp only [List.length_rotate] at hlen
      omega
    · exact hodd
  have hv : Vlist ((p.map (List.map lift)).map (tBlock (metric G) (lift P))) ∈ regular (K:=K) := by
    apply vertex_value_regular
    intro i
    rw [List.getD_eq_getElem _ _ i.isLt]
    have hm := List.getElem_mem i.isLt
    obtain ⟨b,hb,hbval⟩ := List.mem_map.mp hm
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    rw [← hbval]
    exact charge_regular G P c
  have hwgt : (1/(p.length:LaurentSeries K)) ∈ regular (K:=K) := by
    have h := regular_constant (1/(p.length:K))
    change ((inclusion (K:=K)).comp PowerSeries.C) (1/(p.length:K)) ∈ regular at h
    simpa only [map_div₀, map_natCast, map_one] using h
  simp only [Function.comp_def, List.length_map, List.map_map] at hv ⊢
  exact (regular (K:=K)).mul_mem ((regular (K:=K)).mul_mem hwgt hv) hc

/-- Recoiling hard momenta are allowed: the actual source is X^4 times a power series. -/
theorem singlet_soft_order_four (G : Matrix ι ι K) (P : ι → PowerSeries K)
    (w : List (ι → PowerSeries K)) (hr : CyclicRegularChannels G w) :
    ∃ A : PowerSeries K,
      treeSum (metric G) ((inclusion (PowerSeries.X : PowerSeries K)) • lift P) (w.map lift) =
        inclusion ((PowerSeries.X : PowerSeries K)^4*A) := by
  obtain ⟨A,hA⟩ := RingHom.mem_range.mp (treeSum_regular G P w hr)
  refine ⟨A,?_⟩
  rw [ChiralBridge.treeSum_singlet_scale, map_mul, map_pow, hA]

end

end YMEYM.ChiralSoftRegular
