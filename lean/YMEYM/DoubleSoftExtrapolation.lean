import YMEYM.DoubleSoftContract

namespace PionProjection.DoubleSoft.G1

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A line of splittings with fixed total. At zero both vectors are half the total;
at one the first vector is the requested direction. -/
def splitLine (P p : V) (t : K) : V :=
  (2 : K)⁻¹ • P + t • (p - (2 : K)⁻¹ • P)

@[simp] theorem splitLine_zero (P p : V) : splitLine P p (0 : K) = (2 : K)⁻¹ • P := by
  simp [splitLine]

@[simp] theorem splitLine_one (P p : V) : splitLine P p (1 : K) = p := by
  simp [splitLine]

private theorem affine_ne_zero_of_avoid {a d t : K} (ha : a ≠ 0)
    (ht : t ≠ -a / d) : a + t*d ≠ 0 := by
  by_cases hd : d = 0
  · simpa [hd] using ha
  · intro h
    apply ht
    apply (eq_div_iff hd).2
    linear_combination h

def goodSplit (B : LinearMap.BilinForm K V) (l r P u : V) : Prop :=
  B l u ≠ 0 ∧ B l (P-u) ≠ 0 ∧ B r u ≠ 0 ∧ B r (P-u) ≠ 0

variable [CharZero K]

theorem two_good_splits (B : LinearMap.BilinForm K V) (l r P p : V)
    (hl : B l P ≠ 0) (hr : B r P ≠ 0) :
    goodSplit B l r P (splitLine P p (0 : K)) ∧
    ∃ t : K, t ≠ 0 ∧ goodSplit B l r P (splitLine P p t) := by
  classical
  let A (k : V) := (2 : K)⁻¹ * B k P
  let D (k : V) := B k p - A k
  have hA (k : V) (hk : B k P ≠ 0) : A k ≠ 0 :=
    mul_ne_zero (inv_ne_zero (by norm_num)) hk
  have first (k : V) (t : K) : B k (splitLine P p t) = A k + t * D k := by
    simp [splitLine, A, D, map_smul, smul_eq_mul]
  have second (k : V) (t : K) : B k (P - splitLine P p t) = A k + t * (-D k) := by
    rw [map_sub,first]
    dsimp [A,D]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [goodSplit,first,second,zero_mul,add_zero] using
      And.intro (hA l hl) (And.intro (hA l hl) (And.intro (hA r hr) (hA r hr)))
  · letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ({0, -(A l) / D l, -(A l) / (-D l), -(A r) / D r, -(A r) / (-D r)} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    unfold goodSplit
    simp only [first,second]
    exact ⟨t, ht.1, affine_ne_zero_of_avoid (hA l hl) ht.2.1,
      affine_ne_zero_of_avoid (hA l hl) ht.2.2.1, affine_ne_zero_of_avoid (hA r hr) ht.2.2.2.1,
      affine_ne_zero_of_avoid (hA r hr) ht.2.2.2.2⟩

/-- An affine coefficient which vanishes at all regular auxiliary splittings
also vanishes at the original splitting. -/
theorem affine_vanish_at_target (B : LinearMap.BilinForm K V) (l r P p : V)
    (hl : B l P ≠ 0) (hr : B r P ≠ 0) (f : K → K) (c m : K)
    (hline : ∀ t, f t = c + t*m)
    (hgood : ∀ t, goodSplit B l r P (splitLine P p t) → f t = 0) : f 1 = 0 := by
  obtain ⟨hg0,t,ht,hgt⟩ := two_good_splits B l r P p hl hr
  have hc := hgood 0 hg0
  rw [hline] at hc
  simp only [zero_mul,add_zero] at hc
  have hm := hgood t hgt
  rw [hline,hc,zero_add] at hm
  rw [hline,hc,(mul_eq_zero.mp hm).resolve_left ht]
  simp

open YMEYM.CayleyTwoJet

theorem zeroJet_at_one_of_good (B : LinearMap.BilinForm K V) (L R p P : V)
    (hL : B L P ≠ 0) (hR : B R P ≠ 0) {F : K → LaurentSeries K} {c : K}
    (hF : RegularJet F c)
    (hgood : ∀ t : K,
      let u := (1/2 : K) • P + t • (p - (1/2 : K) • P)
      let v := P-u
      B L u ≠ 0 → B L v ≠ 0 → B R u ≠ 0 → B R v ≠ 0 → Jet (F t) 0 0) :
    Jet (F 1) 0 0 := by
  have good (t : K) (g : goodSplit B L R P (splitLine P p t)) : Jet (F t) 0 0 := by
    rcases g with ⟨g₁,g₂,g₃,g₄⟩
    simpa only [one_div] using hgood t (by simpa only [splitLine,one_div] using g₁)
      (by simpa only [splitLine,one_div] using g₂) (by simpa only [splitLine,one_div] using g₃)
      (by simpa only [splitLine,one_div] using g₄)
  obtain ⟨a,m,hs⟩ := hF
  have hz := (hs 0).unique (good 0 (two_good_splits B L R P p hL hR).1)
  have slope := affine_vanish_at_target B L R P p hL hR (fun t => a+t*m) a m
    (fun _ => rfl) (fun t hg => ((hs t).unique (good t hg)).2)
  simpa only [hz.1,slope] using hs 1

end
end PionProjection.DoubleSoft.G1
