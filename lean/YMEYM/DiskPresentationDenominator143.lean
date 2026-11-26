import YMEYM.DiskActualPeriodSpecialization
import YMEYM.CayleyDenominator
import YMEYM.SourceShiftNumerator

/-! A polynomial numerator for the actual disk source with an explicit
presentation denominator. The denominator includes every Cayley column's
proper interval propagators; reduction to physical cyclic channels is separate. -/
set_option autoImplicit false
namespace YMEYM.DiskPresentationDenominator143
open DiskKernelRows DiskSource DiskActualPeriodSpecialization CayleyDenominator
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem actualPeriod_mem (Rg : Subring K) (hQ : ∀ q : ℚ, algebraMap ℚ K q ∈ Rg)
    (n : ℕ) (s : ℕ → ℕ → K) (hs : ∀ i j, s i j ∈ Rg) (β δ : List ℕ) :
    actualPeriod K n s β δ ∈ Rg := by
  let e : MvPolynomial (ℕ × ℕ) ℚ →+* Rg :=
    MvPolynomial.eval₂Hom ((algebraMap ℚ K).codRestrict Rg hQ)
      (fun ij => ⟨s ij.1 ij.2, hs ij.1 ij.2⟩)
  have he : Rg.subtype.comp e =
      MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ij : ℕ × ℕ => s ij.1 ij.2) := by
    ext <;> simp [e]
  change MvPolynomial.eval₂Hom (algebraMap ℚ K)
    (fun ij : ℕ × ℕ => s ij.1 ij.2) (DiskActualPeriodFamily.family n β δ) ∈ Rg
  rw [← he]
  exact (e _).property

theorem natInv_mem (Rg : Subring K) (hQ : ∀ q : ℚ, algebraMap ℚ K q ∈ Rg)
    (m : ℕ) : (m : K)⁻¹ ∈ Rg := by
  simpa using hQ ((m : ℚ)⁻¹)

omit [CharZero K] in
theorem E_mem (Rg : Subring K) (n : ℕ) (s : ℕ → ℕ → K)
    (hs : ∀ i j, s i j ∈ Rg) (l : ℕ) (r : List ℕ) : E n s l r ∈ Rg := by
  unfold E
  apply Rg.add_mem
  · apply Rg.add_mem
    · exact Rg.add_mem (Rg.sub_mem (Rg.neg_mem (hs 1 n)) (hs 2 (n - 1)))
        (Rg.mul_mem (Rg.pow_mem (Rg.neg_mem Rg.one_mem) _) (hs l (n - 1)))
    · apply Rg.list_sum_mem
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact Rg.mul_mem (intCast_mem Rg _) (Rg.add_mem (hs j (n - 1)) (hs (j + 1) (n - 1)))
  · apply Rg.list_sum_mem
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact Rg.mul_mem (intCast_mem Rg _) (hs p.1 p.2)

omit [CharZero K] in
theorem K1_mem (Rg : Subring K) (n : ℕ) (s : ℕ → ℕ → K)
    (hs : ∀ i j, s i j ∈ Rg) (r : List ℕ) : K1row n s r ∈ Rg := by
  apply Rg.list_sum_mem
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  exact Rg.mul_mem (intCast_mem Rg _) (hs t.1 (n - 1))

theorem K3_mem (Rg : Subring K) (hQ : ∀ q : ℚ, algebraMap ℚ K q ∈ Rg)
    (n : ℕ) (s : ℕ → ℕ → K) (hs : ∀ i j, s i j ∈ Rg) (r : List ℕ) :
    K3row n s r ∈ Rg := by
  apply Rg.list_sum_mem
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  apply Rg.mul_mem (intCast_mem Rg _)
  simp only [div_eq_mul_inv]
  exact Rg.sub_mem
    (Rg.mul_mem (Rg.mul_mem (Rg.neg_mem (hs t.1 (n - 1)))
      (Rg.pow_mem (E_mem Rg n s hs t.1 t.2) 2)) (natInv_mem Rg hQ 2))
    (Rg.mul_mem (Rg.pow_mem (hs t.1 (n - 1)) 3) (natInv_mem Rg hQ 6))

variable {V : Type*} [AddCommGroup V] [Module K V]

def columnDen (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (r : List ℕ) : K := pden B (diskWord K k P r).dropLast

def presentationDen (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (n : ℕ) : K := ((columns n).map (columnDen B k P)).prod

omit [CharZero K] in
theorem columnDen_mem (Rg : Subring K) (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (r : List ℕ)
    (hpair : ∀ u ∈ diskWord K k P r, ∀ v ∈ diskWord K k P r, B u v ∈ Rg) :
    columnDen B k P r ∈ Rg := by
  unfold columnDen pden
  apply Rg.prod_mem
  intro q _
  exact prop_mem B Rg (fun u hu v hv => hpair u ((List.dropLast_sublist _).subset hu)
    v ((List.dropLast_sublist _).subset hv)) _ (seg_infix _ _)

omit [CharZero K] in
theorem Cvec_mul_presentationDen_mem (Rg : Subring K) (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ)
    (hpair : ∀ r ∈ columns n, ∀ u ∈ diskWord K k P r,
      ∀ v ∈ diskWord K k P r, B u v ∈ Rg)
    (r : List ℕ) (hr : r ∈ columns n) :
    Cvec B k P n r * presentationDen B k P n ∈ Rg := by
  classical
  let ds := (columns n).map (columnDen B k P)
  have hmem : columnDen B k P r ∈ ds := List.mem_map.mpr ⟨r, hr, rfl⟩
  have hrest : (ds.erase (columnDen B k P r)).prod ∈ Rg := by
    apply Rg.list_prod_mem
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hx)
    exact columnDen_mem Rg B k P t (hpair t ht)
  have hnum : Cvec B k P n r * columnDen B k P r ∈ Rg :=
    amplitude_mul_pden_mem B Rg (diskWord K k P r) (hpair r hr)
  change Cvec B k P n r * ds.prod ∈ Rg
  rw [← List.prod_erase hmem, ← mul_assoc]
  exact Rg.mul_mem hnum hrest

theorem actual_source_mul_presentationDen_mem (Rg : Subring K)
    (hQ : ∀ q : ℚ, algebraMap ℚ K q ∈ Rg) (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ)
    (hs : ∀ i j, mandelstam B k P n i j ∈ Rg)
    (hpair : ∀ r ∈ columns n, ∀ u ∈ diskWord K k P r,
      ∀ v ∈ diskWord K k P r, B u v ∈ Rg) :
    DiskSourceRelabel.diskSourceOf B (actualPeriod K) k P n *
      presentationDen B k P n ∈ Rg := by
  unfold DiskSourceRelabel.diskSourceOf diskSource diskSourceCanonical
  rw [mul_assoc, add_mul, mul_assoc]
  apply Rg.mul_mem (natCast_mem Rg 2)
  apply Rg.add_mem
  · rw [← List.sum_map_mul_right]
    apply Rg.list_sum_mem
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rw [mul_assoc]
    exact Rg.mul_mem (K3_mem Rg hQ n _ hs r)
      (Cvec_mul_presentationDen_mem Rg B k P n hpair r hr)
  · apply Rg.mul_mem (by simpa using natInv_mem Rg hQ 6)
    rw [← List.sum_map_mul_right]
    apply Rg.list_sum_mem
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    rw [mul_assoc]
    apply Rg.mul_mem (K1_mem Rg n _ hs r)
    rw [← List.sum_map_mul_right]
    apply Rg.list_sum_mem
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [mul_assoc]
    exact Rg.mul_mem (actualPeriod_mem Rg hQ n _ hs r t)
      (Cvec_mul_presentationDen_mem Rg B k P n hpair t ht)

omit [CharZero K] in
theorem presentationDen_ne_zero (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (n : ℕ)
    (hreg : ∀ r ∈ columns n, RegularWord B (diskWord K k P r).dropLast) :
    presentationDen B k P n ≠ 0 := by
  apply List.prod_ne_zero
  intro hz
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hz
  have hcol : columnDen B k P r ≠ 0 := by
    unfold columnDen
    rw [pden_eq]
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq
    obtain ⟨hql, hodd, h3, hlt⟩ := mem_pivs.mp hq
    exact hreg r hr q.1 q.2 h3 hlt hodd hql
  exact hcol he

section Coordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
theorem pairing_mem_of_components (Rg : Subring K) (G : Matrix ι ι K)
    (hG : ∀ i j, G i j ∈ Rg) (x y : ι → K)
    (hx : ∀ i, x i ∈ Rg) (hy : ∀ i, y i ∈ Rg) :
    Matrix.toBilin' G x y ∈ Rg := by
  rw [Matrix.toBilin'_apply]
  apply Rg.sum_mem
  intro i _
  apply Rg.sum_mem
  intro j _
  exact Rg.mul_mem (Rg.mul_mem (hx i) (hG i j)) (hy j)

omit [Fintype ι] [DecidableEq ι] in
theorem endpoint_component_mem (Rg : Subring K)
    (hQ : ∀ q : ℚ, algebraMap ℚ K q ∈ Rg)
    (k : ℕ → ι → K) (P : ι → K) (n : ℕ)
    (hk : ∀ i j, k i j ∈ Rg) (hP : ∀ j, P j ∈ Rg) (i : ℕ) (j : ι) :
    endpointLegN K k P n i j ∈ Rg := by
  unfold endpointLegN
  split
  · exact hk i j
  · split
    · exact Rg.mul_mem (by simpa using natInv_mem Rg hQ 2) (hP j)
    · exact Rg.zero_mem

omit [Fintype ι] [DecidableEq ι] in
theorem diskWord_component_mem (Rg : Subring K)
    (hQ : ∀ q : ℚ, algebraMap ℚ K q ∈ Rg)
    (k : ℕ → ι → K) (P : ι → K)
    (hk : ∀ i j, k i j ∈ Rg) (hP : ∀ j, P j ∈ Rg)
    (r : List ℕ) (x : ι → K) (hx : x ∈ diskWord K k P r) (j : ι) : x j ∈ Rg := by
  simp only [diskWord, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with (hx | hx) | hx
  · subst x
    exact hk 1 j
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hk i j
  · have he : x = (1 / 2 : K) • P := hx.elim id id
    subst x
    exact Rg.mul_mem (by simpa using natInv_mem Rg hQ 2) (hP j)

open scoped Polynomial

def shiftPresentationDen {N : ℕ} (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) : RatFunc K :=
  presentationDen (CayleyDegree.metric G) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
    (ChiralShift.shifted p a none) (N + 2)

/-- The actual polynomial-period disk source has a polynomial numerator over
its displayed Cayley presentation denominator, for every shift. This is not
the reduced physical-channel denominator required by 031. -/
theorem actual_shift_numerator_exists {N : ℕ} (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) :
    ∃ num : K[X], algebraMap K[X] (RatFunc K) num =
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a * shiftPresentationDen G p a := by
  let Rg : Subring (RatFunc K) := (algebraMap K[X] (RatFunc K)).range
  have hQ : ∀ q : ℚ, algebraMap ℚ (RatFunc K) q ∈ Rg := by
    intro q
    change algebraMap ℚ (RatFunc K) q ∈ (algebraMap K[X] (RatFunc K)).range
    simpa using SourceShiftNumerator.ratFunc_C_mem (K₀ := K) (q : K)
  have hG : ∀ i j, (G.map RatFunc.C) i j ∈ Rg :=
    fun i j => SourceShiftNumerator.ratFunc_C_mem (G i j)
  let k := DiskShiftFamily.kOf (ChiralShift.shifted p a)
  let P := ChiralShift.shifted p a none
  have hk : ∀ i j, k i j ∈ Rg := by
    intro i j
    unfold k DiskShiftFamily.kOf
    split
    · exact SourceShiftNumerator.shifted_component_mem p a _ j
    · exact Rg.zero_mem
  have hP : ∀ j, P j ∈ Rg := fun j => SourceShiftNumerator.shifted_component_mem p a none j
  have hs : ∀ i j, mandelstam (CayleyDegree.metric G) k P (N + 2) i j ∈ Rg := by
    intro i j
    apply Rg.mul_mem (natCast_mem Rg 2)
    exact pairing_mem_of_components Rg (G.map RatFunc.C) hG _ _
      (endpoint_component_mem Rg hQ k P (N + 2) hk hP i)
      (endpoint_component_mem Rg hQ k P (N + 2) hk hP j)
  have hpair : ∀ r ∈ columns (N + 2), ∀ x ∈ diskWord (RatFunc K) k P r,
      ∀ y ∈ diskWord (RatFunc K) k P r, CayleyDegree.metric G x y ∈ Rg := by
    intro r _ x hx y hy
    exact pairing_mem_of_components Rg (G.map RatFunc.C) hG x y
      (diskWord_component_mem Rg hQ k P hk hP r x hx)
      (diskWord_component_mem Rg hQ k P hk hP r y hy)
  exact actual_source_mul_presentationDen_mem Rg hQ (CayleyDegree.metric G) k P (N + 2) hs hpair

theorem actual_shift_quotient_exists {N : ℕ} (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hreg : ∀ r ∈ columns (N + 2),
      RegularWord (CayleyDegree.metric G)
        (diskWord (RatFunc K) (DiskShiftFamily.kOf (ChiralShift.shifted p a))
          (ChiralShift.shifted p a none) r).dropLast) :
    shiftPresentationDen G p a ≠ 0 ∧ ∃ num : K[X],
      DiskShiftFamily.diskAz DiskActualPeriodFamily.family G p a =
        algebraMap K[X] (RatFunc K) num / shiftPresentationDen G p a := by
  have hd : shiftPresentationDen G p a ≠ 0 :=
    presentationDen_ne_zero _ _ _ _ hreg
  obtain ⟨num, hnum⟩ := actual_shift_numerator_exists G p a
  exact ⟨hd, num, (eq_div_iff hd).mpr hnum.symm⟩

end Coordinates
end
end YMEYM.DiskPresentationDenominator143
