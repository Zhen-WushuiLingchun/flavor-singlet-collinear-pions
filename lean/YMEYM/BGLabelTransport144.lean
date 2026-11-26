import YMEYM.ActualPeriodRegular138

set_option autoImplicit false
namespace YMEYM.BGLabelTransport144
open DiskPeriodBG DiskKernelRows
variable {K : Type*} [Field K]

def pullback (e : ℕ → ℕ) (s : ℕ → ℕ → K) : ℕ → ℕ → K :=
  fun i j => sp s (e i) (e j)

omit [Field K] in theorem sp_symm (s : ℕ → ℕ → K) (i j : ℕ) : sp s i j = sp s j i := by
  by_cases h : i = j
  · subst j; rfl
  · unfold sp
    split_ifs <;> first | rfl | omega

omit [Field K] in theorem sp_pullback (e : ℕ → ℕ) (s : ℕ → ℕ → K) (i j : ℕ) :
    sp (pullback e s) i j = sp s (e i) (e j) := by
  change (if i ≤ j then sp s (e i) (e j) else sp s (e j) (e i)) = _
  split
  · rfl
  · exact sp_symm s (e j) (e i)

theorem sA_pullback (e : ℕ → ℕ) (s : ℕ → ℕ → K) (A : List ℕ) :
    sA (pullback e s) A = sA s (A.map e) := by
  induction A with
  | nil => rfl
  | cons i A ih => simp only [sA, List.map_cons, sp_pullback, ih, List.map_map, Function.comp_def]

theorem kdot_pullback (e : ℕ → ℕ) (s : ℕ → ℕ → K) (A B : List ℕ) :
    kdot (pullback e s) A B = kdot s (A.map e) (B.map e) := by
  simp only [kdot, sp_pullback, List.map_map, Function.comp_def]

theorem decomp2_map (e : ℕ → ℕ) (A : List ℕ) :
    decomp2 (A.map e) = (decomp2 A).map fun p => (p.1.map e, p.2.map e) := by
  induction A using decomp2.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b A ih =>
    simp only [List.map_cons] at ih
    simp only [List.map_cons, decomp2, ih, List.map_map, Function.comp_def, List.map_nil]

theorem decomp3_map (e : ℕ → ℕ) (A : List ℕ) :
    decomp3 (A.map e) = (decomp3 A).map fun p => (p.1.map e, p.2.1.map e, p.2.2.map e) := by
  simp only [decomp3, decomp2_map, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def]

theorem decomp4_map (e : ℕ → ℕ) (A : List ℕ) :
    decomp4 (A.map e) = (decomp4 A).map fun p =>
      (p.1.map e, p.2.1.map e, p.2.2.1.map e, p.2.2.2.map e) := by
  simp only [decomp4, decomp2_map, decomp3_map, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def]

theorem numerAux_pullback (e : ℕ → ℕ) (s : ℕ → ℕ → K)
    (ph : List ℕ → List ℕ → K × K) (A B : List ℕ) :
    numerAux (pullback e s) (fun U W => ph (U.map e) (W.map e)) A B =
      numerAux s ph (A.map e) (B.map e) := by
  simp only [numerAux, quadPart, cubPart, quartPart, decomp2_map, decomp3_map,
    decomp4_map, List.map_map, Function.comp_def, kdot_pullback]

theorem phiFuel_pullback (e : ℕ → ℕ) (he : Function.Injective e)
    (s : ℕ → ℕ → K) (f : ℕ) (A B : List ℕ) :
    phiFuel (pullback e s) f A B = phiFuel s f (A.map e) (B.map e) := by
  induction f generalizing A B with
  | zero => rfl
  | succ f ih =>
    have hp : (B.map e).Perm (A.map e) ↔ B.Perm A := List.map_perm_map_iff he
    have hf : phiFuel (pullback e s) f = fun U W => phiFuel s f (U.map e) (W.map e) := by
      funext U W
      exact ih U W
    simp only [phiFuel, List.length_map, hp, hf, numerAux_pullback, sA_pullback]

theorem phi_pullback (e : ℕ → ℕ) (he : Function.Injective e)
    (s : ℕ → ℕ → K) (A B : List ℕ) :
    phi (pullback e s) A B = phi s (A.map e) (B.map e) := by
  simpa only [phi, List.length_map] using phiFuel_pullback e he s A.length A B

theorem numer_pullback (e : ℕ → ℕ) (he : Function.Injective e)
    (s : ℕ → ℕ → K) (A B : List ℕ) :
    numer (pullback e s) A B = numer s (A.map e) (B.map e) := by
  have hf : phi (pullback e s) = fun U W => phi s (U.map e) (W.map e) := by
    funext U W
    exact phi_pullback e he s U W
  simp only [numer, hf, numerAux_pullback]

theorem idxOf_map (e : ℕ → ℕ) (he : Function.Injective e) (j : ℕ) (B : List ℕ) :
    (B.map e).idxOf (e j) = B.idxOf j := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    by_cases h : j = b
    · subst b
      simp
    · have hh : e j ≠ e b := fun hh => h (he hh)
      simp [Ne.symm h, Ne.symm hh, ih]

theorem SrecAux_pullback (e : ℕ → ℕ) (he : Function.Injective e) (h1 : e 1 = 1)
    (s : ℕ → ℕ → K) (A B : List ℕ) :
    SrecAux (pullback e s) A B = SrecAux s (A.map e) (B.map e) := by
  induction A generalizing B with
  | nil => rfl
  | cons j A ih =>
    have hm : e j ∈ B.map e ↔ j ∈ B := by simp [List.mem_map, he.eq_iff]
    simp only [List.map_cons, SrecAux, hm, sp_pullback, h1,
      idxOf_map e he, ← List.map_take, List.map_map, Function.comp_def,
      ← List.map_erase he, ih]

theorem Srec_pullback (e : ℕ → ℕ) (he : Function.Injective e) (h1 : e 1 = 1)
    (s : ℕ → ℕ → K) (A B : List ℕ) :
    Srec (pullback e s) A B = Srec s (A.map e) (B.map e) := by
  simpa only [Srec, List.map_reverse] using SrecAux_pullback e he h1 s A.reverse B

theorem regular_pullback (e : ℕ → ℕ) (s : ℕ → ℕ → K) (A : List ℕ)
    (hr : DiskLeadingInsertion.Regular s (A.map e)) :
    DiskLeadingInsertion.Regular (pullback e s) A := by
  intro U hU h2
  rw [sA_pullback]
  exact hr (U.map e) (hU.map e) (by simpa using h2)

theorem proper_regular_pullback (e : ℕ → ℕ) (s : ℕ → ℕ → K) (A : List ℕ)
    (hr : DiskAmputatedSine085.ProperRegular s (A.map e)) :
    DiskAmputatedSine085.ProperRegular (pullback e s) A := by
  intro U hU hlen
  exact regular_pullback e s U (hr (U.map e) (hU.map e) (by simpa using hlen))

variable [CharZero K]

/-- The actual smaller standard-basis period equals its literally relabelled
BG numerator/kernel contraction on the explicit proper-channel domain. -/
theorem actual_period_relabel_on_regular (e : ℕ → ℕ) (he : Function.Injective e)
    (h1 : e 1 = 1) (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β δ : List ℕ) (hβ : β ∈ columns n) (hδ : δ ∈ columns n)
    (hr : DiskLeadingInsertion.Regular s ((1 :: β).map e)) :
    DiskActualPeriodSpecialization.actualPeriod K n (pullback e s) β δ =
      ((columns n).map fun γ =>
        (numer s (1 :: β.map e ++ [e (n - 1)]) (e (n - 1) :: 1 :: γ.map e)).2 *
          (-Srec s (γ.map e) (δ.map e))).sum := by
  rw [ActualPeriodRegular138.actual_period_eq_BG_on_regular n hn (pullback e s)
    β δ hβ hδ (regular_pullback e s (1 :: β) hr)]
  simp only [P2BG, Z2, Smat, numer_pullback e he, Srec_pullback e he h1,
    List.map_cons, List.map_append, List.map_nil, h1]

end YMEYM.BGLabelTransport144
