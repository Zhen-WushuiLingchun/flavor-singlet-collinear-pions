import YMEYM.CayleyTwoJet

/-!
# First jets of the actual Cayley recursion on unit channels

Local repaired continuation; fresh verification is recorded in verification.json.

`α` labels positions. No set of momentum values is used. Regularity is required
only for consecutive subwords, rather than all (possibly nonconsecutive) sublists.
The endpoint and first-jet conclusions below are derived by induction on the
original `CayleyTrees.curr` and `CayleyTrees.numer`.
-/
namespace YMEYM.CayleyJetRecursion
set_option autoImplicit false

noncomputable section
open CayleyTrees ChiralSoftRegular CayleyTwoJet

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*}

/-- Endpoint nonvanishing of the specified actual consecutive denominators. -/
def IntervalUnits (G : Matrix ι ι K) (k0 : α → ι → K) (w : List α) (L : ℕ) : Prop :=
  ∀ u : List α, u <:+: w → 3 ≤ u.length → u.length ≤ L → Odd u.length →
    prop (Matrix.toBilin' G) (u.map k0) ≠ 0

/-- A sum of momentum coordinates has the same first-jet property. -/
theorem total_jet
    (k : α → K → ι → LaurentSeries K) (k0 : α → ι → K)
    (hk : ∀ a i, RegularJet (fun z => k a z i) (k0 a i)) (w : List α) (i : ι) :
    RegularJet (fun z => ((w.map (fun a => k a z)).sum) i) ((w.map k0).sum i) := by
  induction w with
  | nil => simpa using regularJet_zero (K:=K)
  | cons a w ih => simpa using (hk a i).add ih

theorem metric_jet (G : Matrix ι ι K)
    (u v : K → ι → LaurentSeries K) (u0 v0 : ι → K)
    (hu : ∀ i, RegularJet (fun z => u z i) (u0 i))
    (hv : ∀ i, RegularJet (fun z => v z i) (v0 i)) :
    RegularJet (fun z => metric G (u z) (v z)) (Matrix.toBilin' G u0 v0) := by
  simp only [metric, Matrix.toBilin'_apply, Matrix.map_apply]
  apply regularJet_finset_sum
  intro i _
  apply regularJet_finset_sum
  intro j _
  exact ((hu i).mul (regularJet_constant (G i j))).mul (hv j)

theorem prop_jet (G : Matrix ι ι K)
    (k : α → K → ι → LaurentSeries K) (k0 : α → ι → K)
    (hk : ∀ a i, RegularJet (fun z => k a z i) (k0 a i)) (w : List α) :
    RegularJet (fun z => prop (metric G) (w.map (fun a => k a z)))
      (prop (Matrix.toBilin' G) (w.map k0)) := by
  exact metric_jet G _ _ _ _ (total_jet k k0 hk w) (total_jet k k0 hk w)

theorem vertex_jet (G : Matrix ι ι K)
    (k : α → K → ι → LaurentSeries K) (k0 : α → ι → K)
    (hk : ∀ a i, RegularJet (fun z => k a z i) (k0 a i)) (p : List (List α)) :
    RegularJet (fun z => vertex (metric G) (p.map (List.map (fun a => k a z))))
      (vertex (Matrix.toBilin' G) (p.map (List.map k0))) := by
  have hu : ∀ i, RegularJet
      (fun z => oddSum (p.map (List.map (fun a => k a z))) i)
      (oddSum (p.map (List.map k0)) i) := by
    intro i
    simpa only [oddSum, alt_map, ← List.map_flatten] using
      total_jet k k0 hk (alt p).flatten i
  have hb := metric_jet G _ _ _ _ hu hu
  have hs := regularJet_constant ((-1:K)^((p.length-1)/2))
  simpa only [vertex, List.length_map, constant, RingHom.comp_apply,
    map_pow, map_neg, map_one] using hs.mul hb

theorem term_jet (G : Matrix ι ι K)
    (k : α → K → ι → LaurentSeries K) (k0 : α → ι → K)
    (hk : ∀ a i, RegularJet (fun z => k a z i) (k0 a i)) (p : List (List α))
    (hc : ∀ b ∈ p, RegularJet (fun z => curr (metric G) (b.map (fun a => k a z)))
      (curr (Matrix.toBilin' G) (b.map k0))) :
    RegularJet
      (fun z => CayleySingleSoft.term (metric G) (p.map (List.map (fun a => k a z))))
      (CayleySingleSoft.term (Matrix.toBilin' G) (p.map (List.map k0))) := by
  have hp := regularJet_prod p
    (fun b z => curr (metric G) (b.map (fun a => k a z)))
    (fun b => curr (Matrix.toBilin' G) (b.map k0)) hc
  simpa only [CayleySingleSoft.term, List.map_map, Function.comp_def] using
    (vertex_jet G k k0 hk p).mul hp

theorem numerator_jet_of_children (G : Matrix ι ι K)
    (k : α → K → ι → LaurentSeries K) (k0 : α → ι → K)
    (hk : ∀ a i, RegularJet (fun z => k a z i) (k0 a i)) (w : List α)
    (hc : ∀ p ∈ oddSplits w, ∀ b ∈ p,
      RegularJet (fun z => curr (metric G) (b.map (fun a => k a z)))
        (curr (Matrix.toBilin' G) (b.map k0))) :
    RegularJet (fun z => numer (metric G) (w.map (fun a => k a z)))
      (numer (Matrix.toBilin' G) (w.map k0)) := by
  have hs := regularJet_sum (oddSplits w)
    (fun p z => CayleySingleSoft.term (metric G) (p.map (List.map (fun a => k a z))))
    (fun p => CayleySingleSoft.term (Matrix.toBilin' G) (p.map (List.map k0)))
    (fun p hp => term_jet G k k0 hk p (hc p hp))
  simpa only [numer_eq, oddSplits_map, List.map_map,
    CayleySingleSoft.term, Function.comp_def] using hs

/-- All lengths, directly for the accepted current definition. -/
theorem current_jet (G : Matrix ι ι K)
    (k : α → K → ι → LaurentSeries K) (k0 : α → ι → K)
    (hk : ∀ a i, RegularJet (fun z => k a z i) (k0 a i))
    (w : List α) (hr : IntervalUnits G k0 w w.length) :
    RegularJet (fun z => curr (metric G) (w.map (fun a => k a z)))
      (curr (Matrix.toBilin' G) (w.map k0)) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases h1 : w.length=1
    · simp only [curr_eq, List.length_map, h1, if_true]
      exact regularJet_one
    have hcur (z : K) :
        curr (metric G) (w.map (fun a => k a z)) =
          -numer (metric G) (w.map (fun a => k a z)) /
            prop (metric G) (w.map (fun a => k a z)) :=
      curr_of_length_ne_one (metric G) (w:=w.map (fun a => k a z))
        (by simpa only [List.length_map] using h1)
    have hcur0 : curr (Matrix.toBilin' G) (w.map k0) =
        -numer (Matrix.toBilin' G) (w.map k0) / prop (Matrix.toBilin' G) (w.map k0) :=
      curr_of_length_ne_one (Matrix.toBilin' G) (w:=w.map k0)
        (by simpa only [List.length_map] using h1)
    by_cases he : w.length%2=0
    · have hz (z : K) : curr (metric G) (w.map (fun a => k a z))=0 := by
        rw [hcur z, numer_of_even (metric G) (w:=w.map (fun a => k a z))
          (by simpa only [List.length_map] using he)]
        simp
      have hz0 : curr (Matrix.toBilin' G) (w.map k0)=0 := by
        rw [hcur0,numer_of_even (Matrix.toBilin' G) (w:=w.map k0)
          (by simpa only [List.length_map] using he)]
        simp
      simpa only [hz,hz0] using regularJet_zero (K:=K)
    have hodd : Odd w.length := Nat.odd_iff.mpr (by omega)
    have h3 : 3 ≤ w.length := by omega
    have hnum : RegularJet (fun z => numer (metric G) (w.map (fun a => k a z)))
        (numer (Matrix.toBilin' G) (w.map k0)) := by
      apply numerator_jet_of_children G k k0 hk w
      intro p hp b hb
      apply ih b.length (by have := length_lt_of_mem_oddSplits hp hb; omega) b
      · intro c hc hc3 hcl hco
        apply hr c (hc.trans (CayleySingleSoft.block_infix hp hb)) hc3
        · have := length_lt_of_mem_oddSplits hp hb
          omega
        · exact hco
      · rfl
    have hd : prop (Matrix.toBilin' G) (w.map k0) ≠ 0 :=
      hr w (by simp) h3 le_rfl hodd
    have hprop := prop_jet G k k0 hk w
    simpa only [hcur,hcur0,div_eq_mul_inv] using hnum.neg.mul (hprop.inv hd)

/-- The root may be null. Only its proper odd channels must be units. -/
theorem numerator_jet (G : Matrix ι ι K)
    (k : α → K → ι → LaurentSeries K) (k0 : α → ι → K)
    (hk : ∀ a i, RegularJet (fun z => k a z i) (k0 a i))
    (w : List α) (hr : IntervalUnits G k0 w (w.length-2)) :
    RegularJet (fun z => numer (metric G) (w.map (fun a => k a z)))
      (numer (Matrix.toBilin' G) (w.map k0)) := by
  apply numerator_jet_of_children G k k0 hk w
  intro p hp b hb
  apply current_jet G k k0 hk b
  intro c hc h3 hcl hodd
  apply hr c (hc.trans (CayleySingleSoft.block_infix hp hb)) h3
  · have := length_add_two_le_of_mem_oddSplits hp hb
    omega
  · exact hodd

end
end YMEYM.CayleyJetRecursion
