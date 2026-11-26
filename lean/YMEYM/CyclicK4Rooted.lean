import YMEYM.SourceCyclicTrees

/-! The positional four-mark expansion of the cyclic quartic trace.  The
Kset coordinates are the four odd numbers of primitive-current blocks in
four consecutive K words.  This file proves their rotation count against
the literal ChiralAction vertex and treeSum. -/
set_option autoImplicit false
namespace YMEYM.CyclicK4Rooted

noncomputable section
open CayleyTrees ChiralAction SourceCyclicTrees
open scoped Fin.NatCast Fin.CommRing

variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K) (P : V)

/-- The source-vertex variable attached to block position `i`. The fallback
zero is irrelevant on a source partition, where `i < p.length`. -/
def tAt (n : ℕ) (p : List (List V)) (i : Fin n) : K :=
  (p.map (tBlock B P)).getD i 0

/-- Product of the actual Cayley currents of the primitive odd blocks. -/
def currentProd (p : List (List V)) : K := (p.map (curr B)).prod

/-- For `4 + 2Σkᵢ = r`, the four `K=(Dπ)(1+π²)⁻¹` words have respectively
`2kᵢ+1` primitive blocks. Each first block is differentiated. -/
def rootedTerm (r : ℕ) [NeZero r] (p : List (List V)) : K :=
  (-1 : K) ^ (r / 2 - 2) *
    (∑ k ∈ Kset r, quad (tAt B P r p) (marks r k (0 : Fin r))) *
      currentProd B p

def rootedTermSafe (p : List (List V)) : K :=
  if h : p.length = 0 then 0 else
    letI : NeZero p.length := ⟨h⟩
    rootedTerm B P p.length p

/-- The expanded quartic cyclic coefficient. Each `presSet` element retains
its positional cyclic start even when two rotations have identical values. -/
def cyclicK4Expanded (w : List V) : K := by
  classical
  exact ∑ x ∈ presSet w, rootedTermSafe B P x.2

theorem tAt_rotate (p : List (List V)) [NeZero p.length] (k : ℕ)
    (i : Fin p.length) :
    tAt B P p.length (p.rotate k) i =
      tAt B P p.length p (i + (k : Fin p.length)) := by
  let ts := p.map (tBlock B P)
  have hi : (i : ℕ) < (ts.rotate k).length := by
    simpa [ts] using i.isLt
  have hj : ((i + (k : Fin p.length) : Fin p.length) : ℕ) < ts.length := by
    simpa [ts] using (Fin.isLt (i + (k : Fin p.length)))
  simp only [tAt, List.map_rotate]
  change (ts.rotate k).getD (i : ℕ) 0 =
    ts.getD ((i + (k : Fin p.length) : Fin p.length) : ℕ) 0
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
    List.getElem_rotate]
  congr 1
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  simp [ts]

theorem marks_zero_shift (r : ℕ) [NeZero r]
    (a : ℕ × ℕ × ℕ × ℕ) (j : Fin r) :
    marks r a j = tshift j (marks r a 0) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  simp only [marks, tshift, zero_add]
  congr 1 <;> abel

/-- Rotating the primitive block list transfers the distinguished first
mark to the corresponding positional block of the canonical presentation. -/
theorem quad_rotate_marks (p : List (List V)) [NeZero p.length] (j : ℕ)
    (a : ℕ × ℕ × ℕ × ℕ) :
    quad (tAt B P p.length (p.rotate j)) (marks p.length a 0) =
      quad (tAt B P p.length p) (marks p.length a (j : Fin p.length)) := by
  calc
    quad (tAt B P p.length (p.rotate j)) (marks p.length a 0) =
        quad (fun i => tAt B P p.length p (i + (j : Fin p.length)))
          (marks p.length a 0) := by
      congr 1
      funext i
      exact tAt_rotate B P p j i
    _ = quad (tAt B P p.length p) (tshift (j : Fin p.length) (marks p.length a 0)) := rfl
    _ = quad (tAt B P p.length p) (marks p.length a (j : Fin p.length)) := by
      exact congrArg _ (marks_zero_shift p.length a (j : Fin p.length)).symm

theorem currentProd_rotate (p : List (List V)) (j : ℕ) :
    currentProd B (p.rotate j) = currentProd B p := by
  simp only [currentProd, List.map_rotate, (List.rotate_perm _ _).prod_eq]

/-- The four allowed marked roots per odd-gap set, counted by positions in
`Kset × Fin r`; this is the exact fourfold tuple count from ChiralAction. -/
theorem sum_rooted_marks (r : ℕ) [NeZero r] (t : Fin r → K) :
    (∑ j : Fin r, ∑ a ∈ Kset r,
      quad t (marks r a j)) =
      4 * oddGapSum r t := by
  rw [Finset.sum_comm]
  calc
    (∑ a ∈ Kset r, ∑ j : Fin r, quad t (marks r a j)) =
        ∑ x ∈ Kset r ×ˢ (Finset.univ : Finset (Fin r)),
          quad t (marks r x.1 x.2) := by rw [Finset.sum_product]
    _ = ∑ z ∈ cyc4 r, quad t z := sum_Kset_eq_sum_cyc4 r (quad t)
    _ = 4 * oddGapSum r t := by
      simpa only [oddGapSum_eq] using sum_cyc4_eq_four_mul r (quad t) (quad_rot t)

/-- A fixed canonical primitive-block partition has exactly the correct
four-mark total after summing its rooted readings. -/
theorem rootedTerm_orbit (p : List (List V)) [NeZero p.length]
    (hp4 : 4 ≤ p.length) :
    (∑ j ∈ Finset.range p.length,
      rootedTerm B P p.length (p.rotate j)) =
      48 * weight B P p := by
  have hterm (j : Fin p.length) :
      rootedTerm B P p.length (p.rotate (j : ℕ)) =
        (-1 : K) ^ (p.length / 2 - 2) *
          (∑ a ∈ Kset p.length,
            quad (tAt B P p.length p) (marks p.length a j)) * currentProd B p := by
    unfold rootedTerm
    rw [currentProd_rotate]
    congr 2
    apply Finset.sum_congr rfl
    intro a _
    simpa only [Fin.cast_val_eq_self] using quad_rotate_marks B P p (j : ℕ) a
  rw [Finset.sum_range]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_rooted_marks]
  unfold weight Vlist Vphi currentProd tAt
  simp only [List.length_map]
  have h12 : (12 : K) ≠ 0 := by norm_num
  field_simp
  have hlen : (p.map (tBlock B P)).length = p.length :=
    List.length_map (tBlock B P)
  rw [hlen]
  ring

theorem rootedTermSafe_orbit (p : List (List V)) (hp4 : 4 ≤ p.length) :
    (∑ j ∈ Finset.range p.length,
      rootedTermSafe B P (p.rotate j)) =
      48 * weight B P p := by
  letI : NeZero p.length := ⟨by omega⟩
  have hpos (j : ℕ) : (p.rotate j).length ≠ 0 := by
    rw [List.length_rotate]
    omega
  simp_rw [rootedTermSafe, dif_neg (hpos _), List.length_rotate]
  exact rootedTerm_orbit B P p hp4

/-- The positional cyclic quartic K coefficient, expanded into primitive
odd currents and four differentiated starts, equals 48 times the literal
source-rooted tree sum. No endpoint or momentum conservation is used. -/
theorem cyclicK4Expanded_eq_48_treeSum (w : List V) :
    cyclicK4Expanded B P w = 48 * treeSum B P w := by
  classical
  calc
    cyclicK4Expanded B P w =
        ∑ c ∈ canonSet w, ∑ j ∈ Finset.range c.2.length,
          rootedTermSafe B P (c.2.rotate j) := by
      unfold cyclicK4Expanded
      rw [← Finset.sum_fiberwise_of_maps_to (g := canon w.length)
        (t := canonSet w) (fun x hx => canon_mem hx)]
      apply Finset.sum_congr rfl
      intro c hc
      rw [sum_fiber hc]
      simp only [rotPres_snd]
    _ = ∑ c ∈ canonSet w, 48 * weight B P c.2 := by
      apply Finset.sum_congr rfl
      intro c hc
      exact rootedTermSafe_orbit B P c.2
        (four_le_of_mem (mem_canonSet_iff.mp hc).1)
    _ = 48 * treeSum B P w := by
      rw [treeSum_eq_canonSum B P w, canonSum_eq_sum_canonSet]
      exact (Finset.mul_sum ..).symm

end
end YMEYM.CyclicK4Rooted
