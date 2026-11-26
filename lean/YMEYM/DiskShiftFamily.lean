import YMEYM.DiskSourceRelabel
import YMEYM.SourceShiftData
import YMEYM.CayleyFunctorial
import YMEYM.CayleyPoleFactorization
import YMEYM.CayleyLaurentResidue
import YMEYM.SourceCutSewing

/-!
# The actual disk source on the conserved shift, its polynomial period family, and the
disk-side obligation record

This module puts the **actual** general-`n` disk source `YMEYM.DiskSource.diskSource` (through the
kinematics-aware wrapper `YMEYM.DiskSourceRelabel.diskSourceOf`) on the *same* conserved shift
`p_i ↦ (1 - a_i z) p_i` (`YMEYM.ChiralShift.shifted`) that carries the local family of batch 028,
and records what the disk side still owes.

## Contents

* **Coordinate dictionary** (`hardWord`, `kOf`, `kOfList`).  Batch 028 is generic in its label type
  `I`; here `I := Option (Fin N)` with `none` the singlet/parent and `N = n - 2` the number of hard
  pions.  Batch 029 indexes momenta by one-based naturals `1, …, n-2`.  `kOf` and `kOfList`
  translate, and `range_map_kOf` / `range_map_kOfList` identify the two hard words, so that the
  local side of `DiskSource.Theorem1StatementOf` at `n = N + 2` is literally
  `ChiralAction.treeSum B (p none) ((hardWord N).map p)`.
* **The polynomial period family** (`PeriodFamily`, `P2of`, `Extends6`).  A period family is a
  family of *polynomials* in free Mandelstam indeterminates over `ℚ`; `P2of` evaluates it on the
  actual Mandelstam table of the configuration at hand.  `Extends6` pins the six-input member to
  the frozen regular representative of batch 030 (`DiskPeriodRegular.regularRepresentative`), and
  `P2of_six` then identifies `P2of F K 6` with `DiskPeriodRegular.periodWords`.  Nothing in this
  module constructs a general-`n` period family: `exists_extends6` only records that the six-input
  pin is satisfiable.
* **Functoriality** (`mandelstam_map`, `Cvec_map`, `K1row_map`, `K3row_map`,
  `diskSourceCanonical_map`, `diskSourceOf_map`).  Every ingredient of the disk source commutes
  with a ring homomorphism of characteristic-zero fields.
* **The shifted disk source** (`diskAz`, `diskAt`, `εr_diskAz`).  `diskAz` is the actual disk
  source of the shifted configuration, an element of `RatFunc K`; `εr_diskAz` expands it at
  `z = r + X` exactly as the frozen `SourceShiftSoft.εr_Az` expands the local source.
* **The undeformed value** (`diskSourceOf_specializes`, `diskAz_specializes_atZero`,
  `diskAz_atZero`).  On the regular undeformed configuration the expansion at `r = 0` is a power
  series whose constant coefficient is the undeformed disk source `diskAt`.
* **The obligation record** (`DiskShiftInputs`).  A `structure` whose fields are exactly the
  disk-side claims of paper v1.14 about *this* object.

## What is NOT proved here

The fields of `DiskShiftInputs` are **obligations, not theorems**:

* `hrep` — locality of the shifted disk source: only the physical cyclic channels of the hard word
  survive, the half-parent and non-interval channels cancelling (paper `eq:gd-half-zero`,
  `eq:gd-physical-residue`);
* `hdeg` — the degree-eight-plus-channels bound for the disk numerator;
* `hpion` — the pion Adler zeros of the disk numerator;
* `hsinglet` — the third-order singlet zero (`lem:equal-split-soft`);
* `hres` — the single-channel residue of the disk numerator in its final sewn form
  (`eq:gd-sewing`).

None of these is proved in this module or in any module it imports, and no hypothesis anywhere in
this file asserts a value, degree, regularity or residue of `diskAz`, `diskAt` or of a disk
numerator.  The only theorems about `diskAz` proved here are the structural ones
(`εr_diskAz`, `diskAz_specializes_atZero`, `diskAz_atZero`), whose hypotheses are kinematic
(channel norms of the *momenta* at the stated points) together with the *defining* equations of
the numerator and channel polynomials.

Likewise nothing here proves `DiskSource.Theorem1Statement` at any `n > 6`; `seed_six` is only the
`n = 6` instance, re-expressed in the `Option (Fin N)` dictionary, of the frozen
`DiskPeriodRegular.regularDiskSix_eq_treeSum`.
-/

set_option autoImplicit false

namespace YMEYM.DiskShiftFamily

open scoped Polynomial

noncomputable section

/-! ### 0. Characteristic zero of the Laurent series field

`DiskKernelRows.diskSourceCanonical` (hence the whole disk source) is stated over a
characteristic-zero field.  The expansion of the shift at `z = r + X` lands in `LaurentSeries K`,
which Mathlib does not yet know to be of characteristic zero. -/

instance instCharZeroLaurentSeries {K : Type*} [Field K] [CharZero K] :
    CharZero (LaurentSeries K) :=
  -- Search-free proof (Fable, 2026-09-18): the original `FaithfulSMul.algebraMap_injective` route
  -- timed out in typeclass synthesis inside the concatenated root audit file. `algebraMap K
  -- (LaurentSeries K)` is the power-series embedding of `algebraMap K K⟦X⟧`, which is injective by
  -- `HahnSeries.ofPowerSeries_injective` and the constant coefficient.
  charZero_of_injective_algebraMap (R := K) (A := LaurentSeries K)
    (fun a b h => by
      have h2 := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
        (show HahnSeries.ofPowerSeries ℤ K (algebraMap K (PowerSeries K) a)
            = HahnSeries.ofPowerSeries ℤ K (algebraMap K (PowerSeries K) b) from h)
      have h3 := congrArg PowerSeries.constantCoeff h2
      simpa using h3)

/-! ### A. The coordinate dictionary (029/030 ↔ 028) -/

section Dictionary

variable {K : Type*} [Zero K] {ι : Type*} {N : ℕ}

/-- The hard word of the `028` label type `Option (Fin N)`: the `N` hard pions in order, with the
singlet/parent label `none` omitted. -/
def hardWord (N : ℕ) : List (Option (Fin N)) := (List.finRange N).map some

theorem length_hardWord : (hardWord N).length = N := by
  simp [hardWord]

theorem hardWord_nodup : (hardWord N).Nodup :=
  (List.nodup_finRange N).map (Option.some_injective _)

theorem mem_hardWord {o : Option (Fin N)} : o ∈ hardWord N ↔ o ≠ none := by
  constructor
  · rintro h rfl
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact absurd hi (Option.some_ne_none i)
  · intro h
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.mp h
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

theorem none_not_mem_hardWord : (none : Option (Fin N)) ∉ hardWord N := by
  simpa using (mem_hardWord (N := N) (o := none)).not

theorem cover (o : Option (Fin N)) : o = none ∨ o ∈ hardWord N := by
  by_cases h : o = none
  · exact Or.inl h
  · exact Or.inr (mem_hardWord.mpr h)

/-- The one-based `029` momentum assignment of a `028`-indexed configuration: the hard label `i`
(`1 ≤ i ≤ N`) carries `p (some (i-1))`, every other label carries `0`. -/
def kOf (p : Option (Fin N) → ι → K) : ℕ → ι → K := fun i =>
  if h : 1 ≤ i ∧ i ≤ N then p (some ⟨i - 1, by omega⟩) else 0

/-- The one-based `029` momentum assignment of an explicit list of momenta. -/
def kOfList (l : List (ι → K)) : ℕ → ι → K := fun i =>
  if 1 ≤ i ∧ i ≤ l.length then l.getD (i - 1) 0 else 0

theorem range_map_kOf (p : Option (Fin N) → ι → K) :
    ((List.range N).map fun i => kOf p (i + 1)) = (hardWord N).map p := by
  refine List.ext_getElem (by simp [hardWord]) fun i h1 h2 => ?_
  have hi : i < N := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, hardWord, List.getElem_finRange]
  rw [kOf, dif_pos ⟨by omega, by omega⟩]
  rfl

/-- The `029` hard word of `kOf p` at `n = N + 2` is the `028` hard word of `p`. -/
theorem diskSource_hardWord_kOf (p : Option (Fin N) → ι → K) :
    DiskSource.hardWord (kOf p) (N + 2) = (hardWord N).map p := by
  rw [DiskSource.hardWord, Nat.add_sub_cancel]
  exact range_map_kOf p

theorem kOfList_map (p : Option (Fin N) → ι → K) :
    kOfList ((hardWord N).map p) = kOf p := by
  funext i
  simp only [kOfList, kOf, List.length_map, length_hardWord]
  split
  · rename_i h
    have hlt : i - 1 < ((hardWord N).map p).length := by
      simp only [List.length_map, length_hardWord]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [List.getElem_map, hardWord, List.getElem_finRange]
    rfl
  · rfl

theorem range_map_kOfList (l : List (ι → K)) :
    ((List.range l.length).map fun i => kOfList l (i + 1)) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, kOfList]
  rw [if_pos ⟨by omega, by omega⟩, List.getD_eq_getElem _ _ (by omega)]
  rfl

end Dictionary

section DictionaryMap

variable {ι : Type*} {N : ℕ}

/-- Letterwise transport of `kOf` along any zero-preserving map of momentum vectors. -/
theorem kOf_comp {K K' : Type*} [Zero K] [Zero K'] (g : (ι → K) → (ι → K')) (hg : g 0 = 0)
    (p : Option (Fin N) → ι → K) :
    (fun i => g (kOf p i)) = kOf (fun o => g (p o)) := by
  funext i
  simp only [kOf]
  split
  · rfl
  · exact hg

/-- Letterwise transport of `kOfList` along any zero-preserving map of momentum vectors. -/
theorem kOfList_comp {K K' : Type*} [Zero K] [Zero K'] (g : (ι → K) → (ι → K')) (hg : g 0 = 0)
    (l : List (ι → K)) :
    (fun i => g (kOfList l i)) = kOfList (l.map g) := by
  funext i
  simp only [kOfList, List.length_map]
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[i - 1]? with
    | none => simpa using hg
    | some v => rfl
  · exact hg

variable {K K' : Type*} [Field K] [Field K'] (f : K →+* K')

theorem kOf_mapVec (p : Option (Fin N) → ι → K) :
    kOf (fun o => CayleyFunctorial.mapVec f (p o)) = fun i => CayleyFunctorial.mapVec f (kOf p i) :=
  (kOf_comp (CayleyFunctorial.mapVec f) (CayleyFunctorial.mapVec_zero f) p).symm

theorem kOfList_mapVec (l : List (ι → K)) :
    kOfList (l.map (CayleyFunctorial.mapVec f)) =
      fun i => CayleyFunctorial.mapVec f (kOfList l i) :=
  (kOfList_comp (CayleyFunctorial.mapVec f) (CayleyFunctorial.mapVec_zero f) l).symm

end DictionaryMap

/-! ### B. The polynomial period family and its six-input pin -/

/-- A **period family**: for every multiplicity `n` and every pair of basis words `(β, γ)` a
polynomial in the free Mandelstam indeterminates `s_{ab}` with rational coefficients.  Only
polynomials are allowed: no Berends–Giele denominator may survive into the family, exactly as in
batch 030, where the six-input member is the *unique polynomial representative*. -/
abbrev PeriodFamily := ℕ → List ℕ → List ℕ → MvPolynomial (ℕ × ℕ) ℚ

/-- The evaluation of a period family on an actual Mandelstam table. -/
def P2of (F : PeriodFamily) (K : Type*) [Field K] [CharZero K] (n : ℕ) (s : ℕ → ℕ → K)
    (β γ : List ℕ) : K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2) (F n β γ)

/-- The six-input pin: the `n = 6` member of the family is the frozen regular representative of
batch 030, read off the basis-word index `DiskKernelRows.idxSix`. -/
def Extends6 (F : PeriodFamily) : Prop :=
  ∀ β γ, F 6 β γ =
    DiskPeriodRegular.regularRepresentative (DiskKernelRows.idxSix β) (DiskKernelRows.idxSix γ)

/-- The six-input pin is satisfiable: the family that is the regular representative at `n = 6` and
`0` elsewhere.  **No general-`n` period family is constructed here.** -/
theorem exists_extends6 : ∃ F : PeriodFamily, Extends6 F := by
  refine ⟨fun n β γ =>
    if n = 6 then
      DiskPeriodRegular.regularRepresentative (DiskKernelRows.idxSix β) (DiskKernelRows.idxSix γ)
    else 0, ?_⟩
  intro β γ
  simp

/-- **The six-input member of a pinned family is the frozen regular period of batch 030.** -/
theorem P2of_six {K : Type*} [Field K] [CharZero K] {F : PeriodFamily} (hF : Extends6 F)
    (s : ℕ → ℕ → K) : P2of F K 6 s = DiskPeriodRegular.periodWords s := by
  funext β γ
  rw [P2of, hF β γ]
  rfl

/-- **Functoriality of the evaluated period family.**  The coefficient map `algebraMap ℚ K` is the
unique ring homomorphism out of `ℚ`, so it is preserved by any ring homomorphism of fields. -/
theorem P2of_map {K K' : Type*} [Field K] [CharZero K] [Field K'] [CharZero K'] (F : PeriodFamily)
    (f : K →+* K') (n : ℕ) (s : ℕ → ℕ → K) (β γ : List ℕ) :
    f (P2of F K n s β γ) = P2of F K' n (fun i j => f (s i j)) β γ := by
  have h := MvPolynomial.comp_eval₂Hom (algebraMap ℚ K) (fun ab : ℕ × ℕ => s ab.1 ab.2) f
  rw [RingHom.ext_rat (f.comp (algebraMap ℚ K)) (algebraMap ℚ K')] at h
  simpa only [P2of, RingHom.comp_apply] using RingHom.congr_fun h (F n β γ)

/-! ### C. Functoriality of the actual disk source

Every ingredient of `DiskSourceRelabel.diskSourceOf` — the equal-split legs, the Mandelstam
dictionary, the actual Cayley vector `Cvec`, the kernel rows `K₁`, `K₃` and the evaluated period
family — commutes with a ring homomorphism `f : K →+* K'` of characteristic-zero fields, with the
metric transported as `G ↦ G.map f` and the momenta letterwise as `CayleyFunctorial.mapVec f`. -/

section Functorial

open CayleyFunctorial

variable {K K' : Type*} [Field K] [CharZero K] [Field K'] [CharZero K'] (f : K →+* K')
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] [CharZero K'] [Fintype ι] [DecidableEq ι] in
theorem mapVec_half (P : ι → K) :
    mapVec f ((1 / 2 : K) • P) = (1 / 2 : K') • mapVec f P := by
  funext j
  simp only [mapVec, Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, map_one, map_ofNat]

omit [CharZero K] [CharZero K'] [Fintype ι] [DecidableEq ι] in
/-- The general-`n` equal-split legs commute with `mapVec f`. -/
theorem endpointLegN_map (k : ℕ → ι → K) (P : ι → K) (n i : ℕ) :
    DiskSource.endpointLegN K' (fun i => mapVec f (k i)) (mapVec f P) n i
      = mapVec f (DiskSource.endpointLegN K k P n i) := by
  simp only [DiskSource.endpointLegN]
  split
  · rfl
  · split
    · exact (mapVec_half f P).symm
    · exact (mapVec_zero f).symm

omit [CharZero K] [CharZero K'] in
/-- **The general-`n` Mandelstam dictionary is functorial.** -/
theorem mandelstam_map (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K) (n i j : ℕ) :
    DiskSource.mandelstam (Matrix.toBilin' (G.map f)) (fun i => mapVec f (k i)) (mapVec f P) n i j
      = f (DiskSource.mandelstam (Matrix.toBilin' G) k P n i j) := by
  simp only [DiskSource.mandelstam, endpointLegN_map, toBilin'_map, map_mul, map_ofNat]

omit [CharZero K] [CharZero K'] [Fintype ι] [DecidableEq ι] in
theorem diskWord_map (k : ℕ → ι → K) (P : ι → K) (r : List ℕ) :
    DiskSource.diskWord K' (fun i => mapVec f (k i)) (mapVec f P) r
      = (DiskSource.diskWord K k P r).map (mapVec f) := by
  simp only [DiskSource.diskWord, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, mapVec_half]

omit [CharZero K] [CharZero K'] in
/-- **The actual Cayley vector is functorial** (through `CayleyFunctorial.amplitude_map`). -/
theorem Cvec_map (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K) (n : ℕ) (r : List ℕ) :
    DiskSource.Cvec (Matrix.toBilin' (G.map f)) (fun i => mapVec f (k i)) (mapVec f P) n r
      = f (DiskSource.Cvec (Matrix.toBilin' G) k P n r) := by
  rw [DiskSource.Cvec_eq_amplitude, DiskSource.Cvec_eq_amplitude, diskWord_map, amplitude_map]

omit [CharZero K] [CharZero K'] in
theorem q_map (n : ℕ) (s : ℕ → ℕ → K) (l : ℕ) :
    DiskKernelRows.q n (fun i j => f (s i j)) l = f (DiskKernelRows.q n s l) := rfl

theorem E_map (n : ℕ) (s : ℕ → ℕ → K) (l : ℕ) (r : List ℕ) :
    DiskKernelRows.E n (fun i j => f (s i j)) l r = f (DiskKernelRows.E n s l r) := by
  simp only [DiskKernelRows.E, map_add, map_sub, map_neg, map_mul, map_pow, map_one,
    map_list_sum, List.map_map, Function.comp_def, map_intCast]

/-- **Kernel row `K₁` is functorial.** -/
theorem K1row_map (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ) :
    DiskKernelRows.K1row n (fun i j => f (s i j)) r = f (DiskKernelRows.K1row n s r) := by
  simp only [DiskKernelRows.K1row, map_list_sum, List.map_map, Function.comp_def, map_mul,
    map_intCast, q_map]

/-- **Kernel row `K₃` is functorial.** -/
theorem K3row_map (n : ℕ) (s : ℕ → ℕ → K) (r : List ℕ) :
    DiskKernelRows.K3row n (fun i j => f (s i j)) r = f (DiskKernelRows.K3row n s r) := by
  simp only [DiskKernelRows.K3row, map_list_sum, List.map_map, Function.comp_def, map_mul,
    map_sub, map_div₀, map_neg, map_pow, map_ofNat, map_intCast, q_map, E_map]

/-- **The canonical disk source is functorial.** -/
theorem diskSourceCanonical_map (n : ℕ) (s : ℕ → ℕ → K) (P2 : List ℕ → List ℕ → K)
    (C : List ℕ → K) (P2' : List ℕ → List ℕ → K') (C' : List ℕ → K')
    (hP2 : ∀ r r', P2' r r' = f (P2 r r')) (hC : ∀ r, C' r = f (C r)) :
    DiskKernelRows.diskSourceCanonical n (fun i j => f (s i j)) P2' C'
      = f (DiskKernelRows.diskSourceCanonical n s P2 C) := by
  simp only [DiskKernelRows.diskSourceCanonical, hP2, hC, K1row_map, K3row_map, map_mul, map_add,
    map_list_sum, List.map_map, Function.comp_def, map_div₀, map_one, map_ofNat]

/-- **The kinematics-aware disk source of a polynomial period family is functorial.** -/
theorem diskSourceOf_map (F : PeriodFamily) (G : Matrix ι ι K) (k : ℕ → ι → K) (P : ι → K)
    (n : ℕ) :
    f (DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (P2of F K) k P n)
      = DiskSourceRelabel.diskSourceOf (Matrix.toBilin' (G.map f)) (P2of F K')
          (fun i => mapVec f (k i)) (mapVec f P) n := by
  have hm : DiskSource.mandelstam (Matrix.toBilin' (G.map f)) (fun i => mapVec f (k i))
        (mapVec f P) n = fun i j => f (DiskSource.mandelstam (Matrix.toBilin' G) k P n i j) := by
    funext i j
    exact mandelstam_map f G k P n i j
  rw [DiskSourceRelabel.diskSourceOf, DiskSourceRelabel.diskSourceOf, DiskSource.diskSource,
    DiskSource.diskSource, hm]
  refine (diskSourceCanonical_map f n (DiskSource.mandelstam (Matrix.toBilin' G) k P n) _ _ _ _
    ?_ ?_).symm
  · intro r r'
    exact (P2of_map F f n _ r r').symm
  · intro r
    exact Cvec_map f G k P n r

end Functorial

/-! ### D. The disk source on the conserved shift

`diskAz` is the **actual** disk source of the shifted configuration `p_i ↦ (1 - a_i z) p_i`, the
same conserved shift `ChiralShift.shifted` that carries the local family of batch 028; `diskAt` is
its undeformed counterpart.  In both, `N` is implicit, determined by the type of `p`. -/

section Shift

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **The actual disk source on the conserved shift.**  `N` hard pions, labels
`Option (Fin N)` with `none` the singlet/parent, `n = N + 2` disk inputs.  The period matrix is the
polynomial family `F` evaluated on the *shifted* Mandelstam table (through
`DiskSourceRelabel.diskSourceOf`), so no frozen numerical period table is reused. -/
def diskAz (F : PeriodFamily) (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) : RatFunc K :=
  DiskSourceRelabel.diskSourceOf (CayleyDegree.metric G) (P2of F (RatFunc K))
    (kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) (N + 2)

/-- **The undeformed disk source** of the same configuration. -/
def diskAt (F : PeriodFamily) (G : Matrix ι ι K) (p : Option (Fin N) → ι → K) : K :=
  DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (P2of F K) (kOf p) (p none) (N + 2)

/-- The shifted hard word expanded at the point `b`, as a word of power series in the soft
parameter. -/
def wS (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) :
    List (ι → PowerSeries K) :=
  (hardWord N).map (SourceShiftSoft.shiftSeries p a b)

/-- The cyclic positional interval `q = (start, length)` of `wS p a b`. -/
def Iq (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) :
    List (ι → PowerSeries K) :=
  ((wS p a b).rotate q.1).take q.2

/-- The complement of the cyclic positional interval `q` in `wS p a b`. -/
def Rq (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) :
    List (ι → PowerSeries K) :=
  ((wS p a b).rotate q.1).drop q.2

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem length_wS (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) :
    (wS p a b).length = N := by
  simp [wS, length_hardWord]

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
theorem cseg_wS_eq (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K) (b : K) (q : ℕ × ℕ) :
    SourceDenominator.cseg (wS p a b) q = Iq p a b q := rfl

end Shift

/-! ### E. The disk-side obligation record

Every field below is a **claim of paper v1.14 about this actual object**, not a theorem of this
development:

* `hrep` — locality of the shifted disk source: `numDisk` is a genuine polynomial numerator over the
  cyclic channel product `cden` of the *hard* word alone, i.e. the half-parent channels and the
  non-interval channels have cancelled (`eq:gd-half-zero`, `eq:gd-physical-residue`);
* `hdeg` — the degree count `8 + 2·|civs N|` for the disk numerator (`eq:soft-degree-count`);
* `hpion` — the pion Adler zeros at the shift points `(a i)⁻¹`;
* `hsinglet` — the third-order singlet zero at `(a none)⁻¹` (`lem:equal-split-soft`);
* `hres` — the simple residue of the normalised disk numerator at a channel root `b`, in its final
  sewn form `eq:gd-sewing`: the amputated Cayley numerator of the cut interval times the disk source
  of the contracted configuration with `N - q.2 + 1` hard pions (i.e. `n' = N - q.2 + 3` inputs),
  divided by the leading coefficient of the cut channel.

**Nothing in this module proves any of them**, and no theorem in this module takes one of them as a
hypothesis. -/

section Record

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **The disk-side obligations of the five-state induction, as a record about the actual
`diskAz`.** -/
structure DiskShiftInputs (F : PeriodFamily) (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (c : K) (chan : Finset K) where
  /-- The polynomial numerator of the shifted disk source over the cyclic channel product of the
  hard word.  **Obligation**: locality (`eq:gd-half-zero`, `eq:gd-physical-residue`). -/
  numDisk : K[X]
  /-- **Obligation**, not proved here. -/
  hrep : algebraMap K[X] (RatFunc K) numDisk =
    diskAz F G p a * SourceDenominator.cden (CayleyDegree.metric G)
      ((hardWord N).map (ChiralShift.shifted p a))
  /-- **Obligation**, not proved here: the degree count. -/
  hdeg : numDisk.natDegree ≤ 8 + 2 * (SourceDenominator.civs N).card
  /-- **Obligation**, not proved here: the pion Adler zeros. -/
  hpion : ∀ i : Fin N, (Polynomial.X - Polynomial.C (a (some i))⁻¹) ∣ numDisk
  /-- **Obligation**, not proved here: the third-order singlet zero. -/
  hsinglet : (Polynomial.X - Polynomial.C (a none)⁻¹) ^ 3 ∣ numDisk
  /-- **Obligation**, not proved here: the sewn single-channel residue `eq:gd-sewing`. -/
  hres : ∀ b ∈ chan, ∀ q ∈ SourceDenominator.civs N, ∀ U : PowerSeries K,
    PowerSeries.constantCoeff U ≠ 0 →
    ChiralSoftRegular.seriesMetric G (SourceDenominator.cseg (wS p a b) q).sum
        (SourceDenominator.cseg (wS p a b) q).sum = PowerSeries.X * U →
    (∀ q' ∈ SourceDenominator.civs N, q' ≠ q →
      CayleyPoleFactorization.Good G (SourceDenominator.cseg (wS p a b) q')) →
    simpleResidue chan (Polynomial.C c⁻¹ * numDisk) b =
      (-(CayleyTrees.numer (Matrix.toBilin' G) ((Iq p a b q).map ChiralSoftRegular.atZero)) *
        DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (P2of F K)
          (kOfList (((Iq p a b q).sum :: Rq p a b q).map ChiralSoftRegular.atZero))
          (ChiralSoftRegular.atZero (SourceShiftSoft.shiftSeries p a b none)) (N - q.2 + 3)) /
      PowerSeries.constantCoeff U

end Record

/-! ### F. Cheap consequences: the six-input seed in the `Option (Fin N)` dictionary -/

section Seed

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

omit [CharZero K] [Fintype ι] [DecidableEq ι] in
/-- The `029` hard word of `kOf p` and the `028` hard word of `p` give the same local source. -/
theorem treeSum_dictionary (B : LinearMap.BilinForm K (ι → K)) (p : Option (Fin N) → ι → K) :
    ChiralAction.treeSum B (p none) ((List.range (N + 2 - 2)).map fun i => kOf p (i + 1))
      = ChiralAction.treeSum B (p none) ((hardWord N).map p) := by
  rw [Nat.add_sub_cancel, range_map_kOf]

/-- **At `N = 4` the undeformed disk source of a pinned family is the frozen regular six-input
disk source of batch 030.** -/
theorem diskAt_six {F : PeriodFamily} (hF : Extends6 F) (G : Matrix ι ι K)
    (p : Option (Fin 4) → ι → K) :
    diskAt F G p = DiskPeriodRegular.regularDiskSix (Matrix.toBilin' G) (kOf p) (p none) := by
  rw [diskAt, show (4 : ℕ) + 2 = 6 from rfl, DiskSourceRelabel.diskSourceOf, P2of_six hF]
  rfl

/-- **The six-input seed.**  Under exactly the kinematic hypotheses of the frozen
`DiskPeriodRegular.regularDiskSix_eq_treeSum`, the undeformed disk source of a pinned family at
`N = 4` equals the local chiral source of the hard word.  This is the `n = 6` instance only; no
statement at `n > 6` is proved anywhere in this module. -/
theorem seed_six {F : PeriodFamily} (hF : Extends6 F) (G : Matrix ι ι K)
    (p : Option (Fin 4) → ι → K)
    (hsymm : ∀ v w, Matrix.toBilin' G v w = Matrix.toBilin' G w v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 6 - 2 → Matrix.toBilin' G (kOf p i) (kOf p i) = 0)
    (hP : Matrix.toBilin' G (p none) (p none) = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (6 - 2), kOf p i) + p none = 0)
    (hreg : DiskSource.RegularChannels (Matrix.toBilin' G) (kOf p) (p none) 6) :
    diskAt F G p = ChiralAction.treeSum (Matrix.toBilin' G) (p none) ((hardWord 4).map p) := by
  rw [diskAt_six hF, DiskPeriodRegular.regularDiskSix_eq_treeSum (Matrix.toBilin' G) (kOf p)
    (p none) hsymm hnull hP hcons hreg, show (6 : ℕ) - 2 = 4 from rfl, range_map_kOf]

end Seed

/-! ### G. The expansion of the shifted disk source at `z = r + X`

This mirrors the frozen `SourceShiftSoft.εr_Az` for the local source: the ring homomorphism
`SourceShiftSoft.εr r : RatFunc K →+* LaurentSeries K` is applied to the *actual* disk source, and
the result is the disk source of the power-series momenta `SourceShiftSoft.shiftSeries p a r`. -/

section Expand

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **The disk source of the conserved shift, expanded at `z = r + X`.** -/
theorem εr_diskAz (F : PeriodFamily) (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (r : K) :
    SourceShiftSoft.εr r (diskAz F G p a)
      = DiskSourceRelabel.diskSourceOf (ChiralSoftRegular.metric G) (P2of F (LaurentSeries K))
          (kOf fun o => ChiralSoftRegular.lift (SourceShiftSoft.shiftSeries p a r o))
          (ChiralSoftRegular.lift (SourceShiftSoft.shiftSeries p a r none)) (N + 2) := by
  have h := diskSourceOf_map (SourceShiftSoft.εr r) F (G.map (RatFunc.C : K →+* RatFunc K))
    (kOf (ChiralShift.shifted p a)) (ChiralShift.shifted p a none) (N + 2)
  rw [SourceShiftSoft.toBilin'_map_εr] at h
  have hk : (fun i => CayleyFunctorial.mapVec (SourceShiftSoft.εr r)
        (kOf (ChiralShift.shifted p a) i))
      = kOf (fun o => ChiralSoftRegular.lift (SourceShiftSoft.shiftSeries p a r o)) := by
    rw [kOf_comp (CayleyFunctorial.mapVec (SourceShiftSoft.εr r))
      (CayleyFunctorial.mapVec_zero _) (ChiralShift.shifted p a)]
    congr 1
    funext o
    exact SourceShiftSoft.mapVec_εr_shifted p a r o
  rw [diskAz, SourceShiftSoft.cayleyMetric_eq, h, hk, SourceShiftSoft.mapVec_εr_shifted]

end Expand

/-! ### H. Specialization of the disk source at the endpoint of a regular formal path

The disk source is a polynomial expression (the kernel rows `K₁`, `K₃`, the evaluated period family
`P2of`) in the pairings of the path momenta and in the actual Cayley vectors `Cvec`.  Each pairing
specializes to its endpoint value, and each `Cvec = CayleyTrees.amplitude = numer (dropLast)`
specializes to the endpoint amplitude as soon as every proper odd sub-*interval* of the amputated
disk word has nonzero endpoint norm — which is exactly the first conjunct of
`DiskSource.RegularChannels`.  The frozen infix specialization lemma
`CayleyPoleFactorization.numerator_specializes_infix` is what makes the contiguous (interval)
hypothesis suffice; the sublist-indexed `CayleySoftRegular.numerator_specializes` would need more. -/

section SpecScalar

open CayleySoftRegular ChiralSoftRegular

variable {K : Type*} [Field K]

theorem specializes_sub {x y : LaurentSeries K} {u v : K}
    (hx : Specializes x u) (hy : Specializes y v) : Specializes (x - y) (u - v) := by
  simpa only [sub_eq_add_neg] using specializes_add hx (specializes_neg hy)

theorem specializes_pow {x : LaurentSeries K} {u : K} (hx : Specializes x u) (m : ℕ) :
    Specializes (x ^ m) (u ^ m) := by
  induction m with
  | zero => simpa using specializes_one (K := K)
  | succ m ih => simpa only [pow_succ] using specializes_mul ih hx

theorem specializes_div {x y : LaurentSeries K} {u v : K}
    (hx : Specializes x u) (hy : Specializes y v) (hv : v ≠ 0) :
    Specializes (x / y) (u / v) := by
  simpa only [div_eq_mul_inv] using specializes_mul hx (specializes_inv hy hv)

theorem specializes_intCast (m : ℤ) : Specializes ((m : LaurentSeries K)) ((m : K)) :=
  ⟨(m : PowerSeries K), by simp, by simp⟩

theorem specializes_two : Specializes ((2 : LaurentSeries K)) ((2 : K)) := by
  refine ⟨(2 : PowerSeries K), ?_, ?_⟩
  · exact map_ofNat _ 2
  · exact map_ofNat _ 2

theorem specializes_six : Specializes ((6 : LaurentSeries K)) ((6 : K)) := by
  refine ⟨(6 : PowerSeries K), ?_, ?_⟩
  · exact map_ofNat _ 6
  · exact map_ofNat _ 6

variable [CharZero K]

theorem two_ne_zero_laurent : (2 : LaurentSeries K) ≠ 0 := by simp

/-- The unique ring homomorphism out of `ℚ` is preserved by the endpoint evaluation. -/
theorem specializes_algebraMap_rat (x : ℚ) :
    Specializes (algebraMap ℚ (LaurentSeries K) x) (algebraMap ℚ K x) := by
  refine ⟨PowerSeries.C (algebraMap ℚ K x), ?_, by simp⟩
  have h : ((inclusion (K := K)).comp
        ((PowerSeries.C : K →+* PowerSeries K).comp (algebraMap ℚ K : ℚ →+* K)))
      = (algebraMap ℚ (LaurentSeries K) : ℚ →+* LaurentSeries K) :=
    RingHom.ext_rat _ _
  simpa only [RingHom.comp_apply] using RingHom.congr_fun h x

theorem inclusion_half : inclusion (PowerSeries.C (1 / 2 : K)) = (1 / 2 : LaurentSeries K) := by
  have h2 : (inclusion (PowerSeries.C (2 : K)) : LaurentSeries K) = 2 := by
    rw [map_ofNat, map_ofNat]
  rw [eq_div_iff (two_ne_zero_laurent (K := K)), ← h2, ← map_mul, ← map_mul,
    show (1 / 2 : K) * 2 = 1 by norm_num, map_one, map_one]

end SpecScalar

section SpecVector

open CayleySoftRegular ChiralSoftRegular

variable {K : Type*} [Field K] [CharZero K] {ι : Type*}

omit [CharZero K] in
theorem lift_zero : ChiralSoftRegular.lift (0 : ι → PowerSeries K) = 0 := by
  funext j
  simp [ChiralSoftRegular.lift]

omit [CharZero K] in
theorem atZero_zero : ChiralSoftRegular.atZero (0 : ι → PowerSeries K) = 0 := by
  funext j
  simp [ChiralSoftRegular.atZero]

/-- Half of a power-series momentum, the equal-split half-parent. -/
def halfVec (v : ι → PowerSeries K) : ι → PowerSeries K :=
  fun j => PowerSeries.C (1 / 2 : K) * v j

theorem lift_halfVec (v : ι → PowerSeries K) :
    ChiralSoftRegular.lift (halfVec v) = (1 / 2 : LaurentSeries K) • ChiralSoftRegular.lift v := by
  funext j
  simp only [ChiralSoftRegular.lift, halfVec, map_mul, Pi.smul_apply, smul_eq_mul, inclusion_half]

omit [CharZero K] in
theorem atZero_halfVec (v : ι → PowerSeries K) :
    ChiralSoftRegular.atZero (halfVec v) = (1 / 2 : K) • ChiralSoftRegular.atZero v := by
  funext j
  simp [ChiralSoftRegular.atZero, halfVec]

/-- The power-series equal-split legs. -/
def legS (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ) : ℕ → ι → PowerSeries K :=
  fun i => if 1 ≤ i ∧ i ≤ n - 2 then q i else if i = n - 1 ∨ i = n then halfVec Q else 0

theorem endpointLegN_lift (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n i : ℕ) :
    DiskSource.endpointLegN (LaurentSeries K) (fun i => ChiralSoftRegular.lift (q i))
        (ChiralSoftRegular.lift Q) n i = ChiralSoftRegular.lift (legS q Q n i) := by
  by_cases h1 : 1 ≤ i ∧ i ≤ n - 2
  · simp only [DiskSource.endpointLegN, legS, if_pos h1]
  · by_cases h2 : i = n - 1 ∨ i = n
    · simp only [DiskSource.endpointLegN, legS, if_neg h1, if_pos h2]
      exact (lift_halfVec Q).symm
    · simp only [DiskSource.endpointLegN, legS, if_neg h1, if_neg h2]
      exact lift_zero.symm

omit [CharZero K] in
theorem endpointLegN_atZero (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n i : ℕ) :
    DiskSource.endpointLegN K (fun i => ChiralSoftRegular.atZero (q i))
        (ChiralSoftRegular.atZero Q) n i = ChiralSoftRegular.atZero (legS q Q n i) := by
  by_cases h1 : 1 ≤ i ∧ i ≤ n - 2
  · simp only [DiskSource.endpointLegN, legS, if_pos h1]
  · by_cases h2 : i = n - 1 ∨ i = n
    · simp only [DiskSource.endpointLegN, legS, if_neg h1, if_pos h2]
      exact (atZero_halfVec Q).symm
    · simp only [DiskSource.endpointLegN, legS, if_neg h1, if_neg h2]
      exact atZero_zero.symm

/-- The power-series equal-split disk word of the ordering `r`. -/
def diskWordS (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (r : List ℕ) :
    List (ι → PowerSeries K) :=
  [q 1] ++ r.map q ++ [halfVec Q, halfVec Q]

theorem diskWordS_lift (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (r : List ℕ) :
    (diskWordS q Q r).map ChiralSoftRegular.lift
      = DiskSource.diskWord (LaurentSeries K) (fun i => ChiralSoftRegular.lift (q i))
          (ChiralSoftRegular.lift Q) r := by
  simp only [diskWordS, DiskSource.diskWord, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, lift_halfVec]

omit [CharZero K] in
theorem diskWordS_atZero (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (r : List ℕ) :
    (diskWordS q Q r).map ChiralSoftRegular.atZero
      = DiskSource.diskWord K (fun i => ChiralSoftRegular.atZero (q i))
          (ChiralSoftRegular.atZero Q) r := by
  simp only [diskWordS, DiskSource.diskWord, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def, atZero_halfVec]

end SpecVector

section SpecDisk

open CayleySoftRegular ChiralSoftRegular CayleyTrees

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharZero K] in
/-- **The contiguous channel exclusions of `DiskSource.RegularWord` give the interval regularity
of `CayleyPoleFactorization`.**  Every infix of `w` is a contiguous sub-block `subBlock w i l`. -/
theorem intervalGood_of_regularWord (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (h : DiskSource.RegularWord (Matrix.toBilin' G) (w.map atZero)) :
    CayleyPoleFactorization.IntervalGood G w (w.length - 2) := by
  intro c hc h3 hcl hodd
  obtain ⟨s, t, hst⟩ := hc
  have hw : w = s ++ (c ++ t) := by rw [← hst, List.append_assoc]
  have hlen : w.length = s.length + (c.length + t.length) := by
    rw [hw]; simp
  have hmap : w.map atZero = (s.map atZero) ++ ((c.map atZero) ++ (t.map atZero)) := by
    rw [hw]; simp
  have hsub : DiskSource.subBlock (w.map atZero) s.length c.length = c.map atZero := by
    rw [DiskSource.subBlock, hmap, List.drop_left' (by simp), List.take_left' (by simp)]
  have hgood := h s.length c.length h3 (by simp only [List.length_map]; omega)
    (Nat.odd_iff.mp hodd) (by simp only [List.length_map]; omega)
  rw [hsub] at hgood
  exact hgood

/-- **The actual Cayley vector specializes** when the amputated disk word has regular endpoint
intervals.  The hypothesis is literally the first conjunct of `DiskSource.RegularChannels` at the
ordering `r`. -/
theorem Cvec_specializes (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n : ℕ) (r : List ℕ)
    (hr : DiskSource.RegularWord (Matrix.toBilin' G)
      (DiskSource.diskWord K (fun i => atZero (q i)) (atZero Q) r).dropLast) :
    Specializes (DiskSource.Cvec (ChiralSoftRegular.metric G)
        (fun i => ChiralSoftRegular.lift (q i)) (ChiralSoftRegular.lift Q) n r)
      (DiskSource.Cvec (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n r) := by
  rw [DiskSource.Cvec_eq_amplitude, DiskSource.Cvec_eq_amplitude, ← diskWordS_lift,
    ← diskWordS_atZero]
  unfold CayleyTrees.amplitude
  rw [← List.map_dropLast, ← List.map_dropLast]
  refine CayleyPoleFactorization.numerator_specializes_infix G _ ?_
  refine intervalGood_of_regularWord G _ ?_
  rw [List.map_dropLast, diskWordS_atZero]
  exact hr

/-- **The general-`n` Mandelstam dictionary specializes.** -/
theorem mandelstam_specializes (G : Matrix ι ι K) (q : ℕ → ι → PowerSeries K)
    (Q : ι → PowerSeries K) (n i j : ℕ) :
    Specializes (DiskSource.mandelstam (ChiralSoftRegular.metric G)
        (fun i => ChiralSoftRegular.lift (q i)) (ChiralSoftRegular.lift Q) n i j)
      (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n i j) := by
  refine ⟨2 * seriesMetric G (legS q Q n i) (legS q Q n j), ?_, ?_⟩
  · rw [DiskSource.mandelstam, endpointLegN_lift, endpointLegN_lift, metric_lift, map_mul,
      map_ofNat]
  · rw [DiskSource.mandelstam, endpointLegN_atZero, endpointLegN_atZero, map_mul, map_ofNat,
      metric_zero]

omit [CharZero K] in
/-- The exponent `E_{ℓρ}` specializes. -/
theorem E_specializes (n : ℕ) (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (h : ∀ i j, Specializes (s' i j) (s i j)) (l : ℕ) (r : List ℕ) :
    Specializes (DiskKernelRows.E n s' l r) (DiskKernelRows.E n s l r) := by
  simp only [DiskKernelRows.E]
  refine specializes_add (specializes_add (specializes_add
    (specializes_sub (specializes_neg (h 1 n)) (h 2 (n - 1)))
    (specializes_mul (specializes_pow (specializes_neg specializes_one) l) (h l (n - 1)))) ?_) ?_
  · exact specializes_sum _ _ _ fun j _ =>
      specializes_mul (specializes_intCast _) (specializes_add (h j (n - 1)) (h (j + 1) (n - 1)))
  · exact specializes_sum _ _ _ fun pp _ => specializes_mul (specializes_intCast _) (h pp.1 pp.2)

omit [CharZero K] in
/-- Kernel row `K₁` specializes. -/
theorem K1row_specializes (n : ℕ) (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (h : ∀ i j, Specializes (s' i j) (s i j)) (r : List ℕ) :
    Specializes (DiskKernelRows.K1row n s' r) (DiskKernelRows.K1row n s r) := by
  simp only [DiskKernelRows.K1row, DiskKernelRows.q]
  exact specializes_sum _ _ _ fun t _ =>
    specializes_mul (specializes_intCast _) (h t.1 (n - 1))

/-- Kernel row `K₃` specializes. -/
theorem K3row_specializes (n : ℕ) (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (h : ∀ i j, Specializes (s' i j) (s i j)) (r : List ℕ) :
    Specializes (DiskKernelRows.K3row n s' r) (DiskKernelRows.K3row n s r) := by
  simp only [DiskKernelRows.K3row, DiskKernelRows.q]
  refine specializes_sum _ _ _ fun t _ => specializes_mul (specializes_intCast _) ?_
  refine specializes_sub ?_ ?_
  · exact specializes_div
      (specializes_mul (specializes_neg (h t.1 (n - 1)))
        (specializes_pow (E_specializes n s' s h t.1 t.2) 2))
      specializes_two (by norm_num)
  · exact specializes_div (specializes_pow (h t.1 (n - 1)) 3) specializes_six (by norm_num)

/-- **The evaluated period family specializes**, by induction on the period polynomial. -/
theorem P2of_specializes (F : PeriodFamily) (n : ℕ) (s' : ℕ → ℕ → LaurentSeries K)
    (s : ℕ → ℕ → K) (h : ∀ i j, Specializes (s' i j) (s i j)) (β γ : List ℕ) :
    Specializes (P2of F (LaurentSeries K) n s' β γ) (P2of F K n s β γ) := by
  simp only [P2of]
  generalize F n β γ = P
  induction P using MvPolynomial.induction_on
  next x => simpa only [MvPolynomial.eval₂Hom_C] using specializes_algebraMap_rat (K := K) x
  next P1 P2 h1 h2 => simpa only [map_add] using specializes_add h1 h2
  next P1 m hP1 =>
    simpa only [map_mul, MvPolynomial.eval₂Hom_X'] using specializes_mul hP1 (h m.1 m.2)

/-- **The canonical disk source specializes.** -/
theorem diskSourceCanonical_specializes (n : ℕ) (s' : ℕ → ℕ → LaurentSeries K) (s : ℕ → ℕ → K)
    (P2' : List ℕ → List ℕ → LaurentSeries K) (P2 : List ℕ → List ℕ → K)
    (C' : List ℕ → LaurentSeries K) (C : List ℕ → K)
    (hs : ∀ i j, Specializes (s' i j) (s i j))
    (hP2 : ∀ r ∈ DiskKernelRows.columns n, ∀ r' ∈ DiskKernelRows.columns n,
      Specializes (P2' r r') (P2 r r'))
    (hC : ∀ r ∈ DiskKernelRows.columns n, Specializes (C' r) (C r)) :
    Specializes (DiskKernelRows.diskSourceCanonical n s' P2' C')
      (DiskKernelRows.diskSourceCanonical n s P2 C) := by
  simp only [DiskKernelRows.diskSourceCanonical]
  refine specializes_mul specializes_two (specializes_add ?_ (specializes_mul ?_ ?_))
  · exact specializes_sum _ _ _ fun r hr =>
      specializes_mul (K3row_specializes n s' s hs r) (hC r hr)
  · exact specializes_div specializes_one specializes_six (by norm_num)
  · exact specializes_sum _ _ _ fun r hr =>
      specializes_mul (K1row_specializes n s' s hs r)
        (specializes_sum _ _ _ fun r' hr' => specializes_mul (hP2 r hr r' hr') (hC r' hr'))

/-- **The kinematics-aware disk source specializes** on a regular formal path.  The only
hypothesis is `DiskSource.RegularChannels` at the endpoint — a condition on the endpoint norms of
the momenta alone. -/
theorem diskSourceOf_specializes (F : PeriodFamily) (G : Matrix ι ι K)
    (q : ℕ → ι → PowerSeries K) (Q : ι → PowerSeries K) (n : ℕ)
    (hreg : DiskSource.RegularChannels (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n) :
    Specializes
      (DiskSourceRelabel.diskSourceOf (ChiralSoftRegular.metric G) (P2of F (LaurentSeries K))
        (fun i => ChiralSoftRegular.lift (q i)) (ChiralSoftRegular.lift Q) n)
      (DiskSourceRelabel.diskSourceOf (Matrix.toBilin' G) (P2of F K)
        (fun i => atZero (q i)) (atZero Q) n) := by
  have hs : ∀ i j, Specializes
      (DiskSource.mandelstam (ChiralSoftRegular.metric G)
        (fun i => ChiralSoftRegular.lift (q i)) (ChiralSoftRegular.lift Q) n i j)
      (DiskSource.mandelstam (Matrix.toBilin' G) (fun i => atZero (q i)) (atZero Q) n i j) :=
    fun i j => mandelstam_specializes G q Q n i j
  simp only [DiskSourceRelabel.diskSourceOf, DiskSource.diskSource]
  refine diskSourceCanonical_specializes n _ _ _ _ _ _ hs (fun r _ r' _ => ?_) (fun r hr => ?_)
  · exact P2of_specializes F n _ _ hs r r'
  · exact Cvec_specializes G q Q n r (hreg.1 r hr)

end SpecDisk

/-! ### I. The undeformed value of the shifted disk source -/

section Undeformed

open CayleySoftRegular ChiralSoftRegular

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- **The expansion of the shifted disk source at `r = 0` is a power series whose constant
coefficient is the undeformed disk source.**  The only hypothesis is the frozen kinematic
regularity `DiskSource.RegularChannels` of the *undeformed* configuration; nothing is assumed about
the value, degree or regularity of `diskAz` itself. -/
theorem diskAz_specializes_atZero (F : PeriodFamily) (G : Matrix ι ι K)
    (p : Option (Fin N) → ι → K) (a : Option (Fin N) → K)
    (hreg : DiskSource.RegularChannels (Matrix.toBilin' G) (kOf p) (p none) (N + 2)) :
    Specializes (SourceShiftSoft.εr (0 : K) (diskAz F G p a)) (diskAt F G p) := by
  have hz : ∀ o : Option (Fin N),
      atZero (SourceShiftSoft.shiftSeries p a (0 : K) o) = p o := by
    intro o
    rw [SourceShiftSoft.atZero_shiftSeries]
    simp
  have hA : (fun i => atZero (kOf (SourceShiftSoft.shiftSeries p a (0 : K)) i)) = kOf p := by
    rw [kOf_comp atZero atZero_zero]
    congr 1
    funext o
    exact hz o
  have hspec := diskSourceOf_specializes F G (kOf (SourceShiftSoft.shiftSeries p a (0 : K)))
    (SourceShiftSoft.shiftSeries p a (0 : K) none) (N + 2) (by rw [hA, hz none]; exact hreg)
  rw [hA, hz none] at hspec
  rw [εr_diskAz, ← kOf_comp ChiralSoftRegular.lift lift_zero
    (SourceShiftSoft.shiftSeries p a (0 : K)), diskAt]
  exact hspec

/-- **The undeformed value of the shifted disk source, read off its polynomial numerator.**  This
mirrors the frozen `SourceShiftData.localShiftData_atZero` on the local side.  The hypotheses
`hrep` and `hcp` are the *defining* equations of the numerator and channel polynomials; `hsplit`
is the splitting of the channel polynomial; `hr0` and `hreg` are kinematic. -/
theorem diskAz_atZero (F : PeriodFamily) (G : Matrix ι ι K) (p : Option (Fin N) → ι → K)
    (a : Option (Fin N) → K) (numDisk cpoly : K[X]) (c : K) (chan : Finset K) (hc0 : c ≠ 0)
    (hrep : algebraMap K[X] (RatFunc K) numDisk =
      diskAz F G p a * SourceDenominator.cden (CayleyDegree.metric G)
        ((hardWord N).map (ChiralShift.shifted p a)))
    (hcp : algebraMap K[X] (RatFunc K) cpoly =
      SourceDenominator.cden (CayleyDegree.metric G) ((hardWord N).map (ChiralShift.shifted p a)))
    (hsplit : cpoly = Polynomial.C c * ∏ b ∈ chan, (Polynomial.X - Polynomial.C b))
    (hr0 : ChiralSoftRegular.CyclicRegularChannels G
      ((hardWord N).map (SourceShiftSoft.shiftSeries p a (0 : K))))
    (hreg : DiskSource.RegularChannels (Matrix.toBilin' G) (kOf p) (p none) (N + 2)) :
    (Polynomial.C c⁻¹ * numDisk).eval 0 / (channelDenominator chan).eval 0 = diskAt F G p := by
  obtain ⟨S, hS, hS0⟩ := diskAz_specializes_atZero F G p a hreg
  have h1 : SourceShiftSoft.εr (0 : K) (algebraMap K[X] (RatFunc K) numDisk)
      = inclusion (S * SourceShiftSoft.shiftDen G p a (0 : K) (hardWord N)) := by
    rw [hrep, map_mul, ← hS, SourceShiftSoft.εr_cden, ← map_mul]
  rw [SourceShiftSoft.εr_algebraMap] at h1
  have hcomp := SourceShiftSoft.inclusion_injective h1
  have hnum0 : Polynomial.eval 0 numDisk = PowerSeries.constantCoeff S *
      PowerSeries.constantCoeff (SourceShiftSoft.shiftDen G p a (0 : K) (hardWord N)) := by
    rw [← map_mul, ← hcomp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp
  have hden0 : PowerSeries.constantCoeff (SourceShiftSoft.shiftDen G p a (0 : K) (hardWord N))
      = c * Polynomial.eval 0 (channelDenominator chan) := by
    rw [SourceShiftData.shiftDen_constantCoeff_eq G p a (0 : K) (hardWord N) cpoly hcp, hsplit,
      Polynomial.eval_mul, Polynomial.eval_C]
    rfl
  have hne : PowerSeries.constantCoeff (SourceShiftSoft.shiftDen G p a (0 : K) (hardWord N)) ≠ 0 :=
    SourceShiftData.shiftDen_constantCoeff_ne_zero G p a (0 : K) (hardWord N) hr0
  have hD : Polynomial.eval 0 (channelDenominator chan) ≠ 0 := by
    intro h
    rw [hden0, h, mul_zero] at hne
    exact hne rfl
  rw [Polynomial.eval_mul, Polynomial.eval_C, hnum0, hden0, hS0]
  field_simp

end Undeformed

end

end YMEYM.DiskShiftFamily
