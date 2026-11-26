import YMEYM.DoubleSoftContract

/-! First-order relations for the regular part of the actual Cayley recursion. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft.G1
noncomputable section

open YMEYM CayleyTrees ChiralSoftRegular CayleyTwoJet
open scoped BigOperators

variable {K : Type*} [Field K]
variable {τ : Type*}

/-- A common endpoint and first coefficients in a specified linear subspace. -/
def FamilyJet (S : Submodule K (τ → K)) (f : τ → LaurentSeries K) (a : K) : Prop :=
  ∃ d : S, ∀ t, Jet (f t) a (d.val t)

theorem FamilyJet.constant (S : Submodule K (τ → K)) (a : K) :
    FamilyJet S (fun _ => constant a) a :=
  ⟨0, fun _ => jet_constant a⟩

theorem FamilyJet.zero (S : Submodule K (τ → K)) : FamilyJet S (fun _ => 0) 0 := by
  simpa using FamilyJet.constant S 0

theorem FamilyJet.one (S : Submodule K (τ → K)) : FamilyJet S (fun _ => 1) 1 := by
  simpa using FamilyJet.constant S 1

variable {S : Submodule K (τ → K)} {f g : τ → LaurentSeries K} {a b : K}

theorem FamilyJet.add (hf : FamilyJet S f a) (hg : FamilyJet S g b) :
    FamilyJet S (fun t => f t + g t) (a + b) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  exact ⟨d + e, fun t => (hd t).add (he t)⟩

theorem FamilyJet.neg (hf : FamilyJet S f a) : FamilyJet S (fun t => -f t) (-a) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨-d, fun t => (hd t).neg⟩

theorem FamilyJet.mul (hf : FamilyJet S f a) (hg : FamilyJet S g b) :
    FamilyJet S (fun t => f t * g t) (a * b) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨e, he⟩ := hg
  refine ⟨b • d + a • e, fun t => ?_⟩
  change Jet (f t * g t) (a * b) (b * d.val t + a * e.val t)
  simpa only [mul_comm] using (hd t).mul (he t)

theorem FamilyJet.inv (hf : FamilyJet S f a) (ha : a ≠ 0) :
    FamilyJet S (fun t => (f t)⁻¹) a⁻¹ := by
  obtain ⟨d, hd⟩ := hf
  refine ⟨(-(a⁻¹ * a⁻¹)) • d, fun t => ?_⟩
  change Jet (f t)⁻¹ a⁻¹ (-(a⁻¹ * a⁻¹) * d.val t)
  convert (hd t).inv ha using 1 <;> ring

private theorem familyJet_sum {α : Type*} (w : List α) (f : α → τ → LaurentSeries K)
    (a : α → K) (hf : ∀ j ∈ w, FamilyJet S (f j) (a j)) :
    FamilyJet S (fun t => (w.map (fun j => f j t)).sum) (w.map a).sum := by
  induction w with
  | nil => exact FamilyJet.zero S
  | cons j w ih => exact (hf j (by simp)).add (ih (fun i hi => hf i (by simp [hi])))

private theorem familyJet_prod {α : Type*} (w : List α) (f : α → τ → LaurentSeries K)
    (a : α → K) (hf : ∀ j ∈ w, FamilyJet S (f j) (a j)) :
    FamilyJet S (fun t => (w.map (fun j => f j t)).prod) (w.map a).prod := by
  induction w with
  | nil => exact FamilyJet.one S
  | cons j w ih => exact (hf j (by simp)).mul (ih (fun i hi => hf i (by simp [hi])))

private theorem familyJet_finsetSum {α : Type*} (w : Finset α) (f : α → τ → LaurentSeries K)
    (a : α → K) (hf : ∀ j ∈ w, FamilyJet S (f j) (a j)) :
    FamilyJet S (fun t => ∑ j ∈ w, f j t) (∑ j ∈ w, a j) := by
  classical
  induction w using Finset.induction_on with
  | empty => simpa using FamilyJet.zero S
  | @insert j w hj ih =>
    simpa [Finset.sum_insert hj] using (hf j (by simp)).add (ih fun i hi => hf i (by simp [hi]))

section Recursion

open CayleyJetRecursion

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : Matrix ι ι K)
variable (k : α → τ → ι → LaurentSeries K) (k0 : α → ι → K)
variable (hk : ∀ a i, FamilyJet S (fun t => k a t i) (k0 a i))

include hk

private theorem totalFamilyJet (w : List α) (i : ι) :
    FamilyJet S (fun t => ((w.map (fun a => k a t)).sum) i) ((w.map k0).sum i) := by
  induction w with
  | nil => exact FamilyJet.zero S
  | cons a w ih => exact (hk a i).add ih

omit hk in
private theorem metricFamilyJet (u v : τ → ι → LaurentSeries K) (u0 v0 : ι → K)
    (hu : ∀ i, FamilyJet S (fun t => u t i) (u0 i))
    (hv : ∀ i, FamilyJet S (fun t => v t i) (v0 i)) :
    FamilyJet S (fun t => metric G (u t) (v t)) (Matrix.toBilin' G u0 v0) := by
  simp only [metric, Matrix.toBilin'_apply, Matrix.map_apply]
  apply familyJet_finsetSum
  intro i _
  apply familyJet_finsetSum
  intro j _
  exact ((hu i).mul (FamilyJet.constant S (G i j))).mul (hv j)

private theorem propFamilyJet (w : List α) :
    FamilyJet S (fun t => prop (metric G) (w.map (fun a => k a t)))
      (prop (Matrix.toBilin' G) (w.map k0)) :=
  metricFamilyJet G _ _ _ _ (totalFamilyJet k k0 hk w) (totalFamilyJet k k0 hk w)

private theorem vertexFamilyJet (p : List (List α)) :
    FamilyJet S (fun t => vertex (metric G) (p.map (List.map (fun a => k a t))))
      (vertex (Matrix.toBilin' G) (p.map (List.map k0))) := by
  have hu : ∀ i, FamilyJet S (fun t => oddSum (p.map (List.map (fun a => k a t))) i)
      (oddSum (p.map (List.map k0)) i) := by
    intro i
    simpa only [oddSum, alt_map, ← List.map_flatten] using totalFamilyJet k k0 hk (alt p).flatten i
  have hb := metricFamilyJet G _ _ _ _ hu hu
  simpa only [vertex, List.length_map, constant, RingHom.comp_apply, map_pow, map_neg, map_one] using
    (FamilyJet.constant S ((-1 : K)^((p.length-1)/2))).mul hb

private theorem termFamilyJet (p : List (List α))
    (hc : ∀ b ∈ p, FamilyJet S (fun t => curr (metric G) (b.map (fun a => k a t)))
      (curr (Matrix.toBilin' G) (b.map k0))) :
    FamilyJet S (fun t => CayleySingleSoft.term (metric G) (p.map (List.map (fun a => k a t))))
      (CayleySingleSoft.term (Matrix.toBilin' G) (p.map (List.map k0))) := by
  have hp := familyJet_prod p
    (fun b t => curr (metric G) (b.map (fun a => k a t)))
    (fun b => curr (Matrix.toBilin' G) (b.map k0)) hc
  simpa only [CayleySingleSoft.term, List.map_map, Function.comp_def] using
    (vertexFamilyJet G k k0 hk p).mul hp

private theorem currFamilyJet (w : List α) (hreg : IntervalUnits G k0 w w.length) :
    FamilyJet S (fun t => curr (metric G) (w.map (fun a => k a t)))
      (curr (Matrix.toBilin' G) (w.map k0)) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length = 1
    · simpa only [curr_eq, List.length_map, h1, ite_true] using FamilyJet.one S
    have hcur (t : τ) :
        curr (metric G) (w.map (fun a => k a t)) =
          -numer (metric G) (w.map (fun a => k a t)) / prop (metric G) (w.map (fun a => k a t)) :=
      curr_of_length_ne_one (metric G) (by simpa only [List.length_map] using h1)
    have hc0 : curr (Matrix.toBilin' G) (w.map k0) =
        -numer (Matrix.toBilin' G) (w.map k0) / prop (Matrix.toBilin' G) (w.map k0) :=
      curr_of_length_ne_one (Matrix.toBilin' G) (by simpa only [List.length_map] using h1)
    by_cases he : w.length % 2 = 0
    · have hz (t : τ) : curr (metric G) (w.map (fun a => k a t)) = 0 := by
        rw [hcur, numer_of_even (metric G) (by simpa only [List.length_map] using he)]
        simp
      have hz0 : curr (Matrix.toBilin' G) (w.map k0) = 0 := by
        rw [hc0, numer_of_even (Matrix.toBilin' G) (by simpa only [List.length_map] using he)]
        simp
      simpa only [hz, hz0] using FamilyJet.zero S
    have hnjet : FamilyJet S (fun t => numer (metric G) (w.map (fun a => k a t)))
        (numer (Matrix.toBilin' G) (w.map k0)) := by
      simp only [numer_eq, oddSplits_map, List.map_map, Function.comp_def]
      apply familyJet_sum
      intro p hp
      have hc (b : List α) (hb : b ∈ p) :
          FamilyJet S (fun t => curr (metric G) (b.map (fun a => k a t)))
            (curr (Matrix.toBilin' G) (b.map k0)) := by
        have hlt := length_lt_of_mem_oddSplits hp hb
        apply ih b.length (by omega) b _ rfl
        intro c hc hc3 hcl hco
        exact hreg c (hc.trans (CayleySingleSoft.block_infix hp hb)) hc3 (by omega) hco
      simpa only [CayleySingleSoft.term, List.map_map, Function.comp_def] using termFamilyJet G k k0 hk p hc
    have hd := hreg w (by simp) (by omega) le_rfl (Nat.odd_iff.mpr (by omega))
    simpa only [hcur, hc0, div_eq_mul_inv] using hnjet.neg.mul ((propFamilyJet G k k0 hk w).inv hd)

/-- Any specified collection of root partitions with unit children. -/
theorem termsFamilyJet (parts : List (List (List α)))
    (hreg : ∀ p ∈ parts, ∀ w ∈ p, IntervalUnits G k0 w w.length) :
    FamilyJet S
      (fun t => (parts.map (fun p => CayleySingleSoft.term (metric G)
        (p.map (List.map (fun a => k a t))))).sum)
      ((parts.map (fun p => CayleySingleSoft.term (Matrix.toBilin' G) (p.map (List.map k0)))).sum) := by
  apply familyJet_sum
  intro p hp
  exact termFamilyJet G k k0 hk p (fun w hw => currFamilyJet G k k0 hk w (hreg p hp w hw))

theorem numerFamilyJet (w : List α) (hreg : IntervalUnits G k0 w (w.length-2)) :
    FamilyJet S (fun t => numer (metric G) (w.map (fun a => k a t)))
      (numer (Matrix.toBilin' G) (w.map k0)) := by
  have h := termsFamilyJet G k k0 hk (oddSplits w) (fun p hp b hb c hc h3 hcl ho =>
    hreg c (hc.trans (CayleySingleSoft.block_infix hp hb)) h3
      (by have := length_add_two_le_of_mem_oddSplits hp hb; omega) ho)
  simpa only [numer_eq, oddSplits_map, List.map_map, Function.comp_def, CayleySingleSoft.term] using h

end Recursion

/-- The linear relations used for the two auxiliary axes and the final interpolation. -/
def slopeRelation [Fintype τ] (c : τ → K) : Submodule K (τ → K) :=
  LinearMap.ker ({
    toFun := fun d => ∑ i, c i * d i
    map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a d
      change (∑ i, c i * (a * d i)) = a * ∑ i, c i * d i
      simp only [Finset.mul_sum, mul_left_comm]
  } : (τ → K) →ₗ[K] K)

theorem mem_slopeRelation [Fintype τ] (c d : τ → K) :
    d ∈ slopeRelation c ↔ (∑ i, c i * d i) = 0 := by
  simp [slopeRelation]

end
end PionProjection.DoubleSoft.G1
