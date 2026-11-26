import YMEYM.DoubleSoftResponseGeometry

/-! A linear first variation of the regular hard numerator, for a fixed
amputated root. The recoil itself may contain arbitrary higher terms. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft
noncomputable section
open YMEYM CayleyTrees CayleyTwoJet CayleyJetRecursion ChiralSoftRegular CayleyCollinearInterpolation

section Affine

variable {K P : Type*} [Field K] [CharZero K] [AddCommGroup P] [Module K P]

private theorem affine_jet_on_lines (f : P → LaurentSeries K) (a : K)
    (h : ∀ x v : P, RegularJet (fun z => f (x + z • v)) a) :
    ∃ (b : K) (D : P →ₗ[K] K), ∀ x, Jet (f x) a (b + D x) := by
  have hex : ∀ x, ∃ d : K, Jet (f x) a d := by
    intro x
    obtain ⟨b, c, hj⟩ := h x 0
    exact ⟨b, by simpa using hj 0⟩
  choose F hF using hex
  have hline (x v : P) (z : K) : F (x + z • v) = F x + z * (F (x + v) - F x) := by
    obtain ⟨b, c, hj⟩ := h x v
    have h₀ : Jet (f x) a b := by simpa using hj 0
    have h₁ : Jet (f (x + v)) a (b + c) := by simpa using hj 1
    rw [(hF _).unique (hj z) |>.2, ← (h₀.unique (hF x)).2, ← (h₁.unique (hF (x + v))).2]
    ring
  have hscale (z : K) (x : P) : F (z • x) = F 0 + z * (F x - F 0) := by
    simpa using hline 0 x z
  let D : P →ₗ[K] K := {
    toFun := fun x => F x - F 0
    map_add' := by
      intro x y
      let t : K := (2 : K)⁻¹
      have ht : 1 - t = t := by
        dsimp [t]
        field_simp
        ring
      have hm : x + t • (y - x) = t • (x + y) := by
        calc
          _ = (1 - t) • x + t • y := by rw [smul_sub, sub_smul, one_smul]; abel
          _ = _ := by rw [ht, smul_add]
      have hmid := hline x (y - x) t
      rw [hm, show x + (y - x) = y by abel, hscale] at hmid
      dsimp [t] at hmid
      field_simp at hmid
      change F (x + y) - F 0 = (F x - F 0) + (F y - F 0)
      linear_combination hmid
    map_smul' := by
      intro z x
      change F (z • x) - F 0 = z * (F x - F 0)
      rw [hscale]
      ring }
  refine ⟨F 0, D, fun x => ?_⟩
  change Jet (f x) a (F 0 + (F x - F 0))
  convert hF x using 1
  ring

end Affine

section Response

variable {K ι : Type*} [Field K]

/-- The three response coordinates vary the whole recoil, the first hard
leg's shift, and the last hard leg's shift. -/
abbrev HardResponseCoords (K ι : Type*) := K × ((ι → K) × (ι → K))

structure HardResponseLeg (K ι : Type*) [Field K] where
  recoil : ι → PowerSeries K
  shift : HardResponseCoords K ι →ₗ[K] (ι → K)

def HardResponseLeg.at (leg : HardResponseLeg K ι) (e : HardResponseCoords K ι) :
    ι → PowerSeries K :=
  e.1 • (leg.recoil - constVec (atZero leg.recoil)) + constVec (atZero leg.recoil) +
    parent (leg.shift e)

private theorem HardResponseLeg.constant_coeff (leg : HardResponseLeg K ι)
    (e : HardResponseCoords K ι) (i : ι) :
    PowerSeries.constantCoeff (leg.at e i) = atZero leg.recoil i := by
  simp [HardResponseLeg.at, atZero, constVec, parent, soft, PowerSeries.constantCoeff_smul]

private theorem HardResponseLeg.linear_coeff (leg : HardResponseLeg K ι)
    (e : HardResponseCoords K ι) (i : ι) :
    PowerSeries.coeff 1 (leg.at e i) = e.1 * PowerSeries.coeff 1 (leg.recoil i) + leg.shift e i := by
  simp [HardResponseLeg.at, atZero, constVec, parent, soft]

private theorem HardResponseLeg.jet_on_line (leg : HardResponseLeg K ι)
    (e d : HardResponseCoords K ι) (i : ι) :
    RegularJet (fun z => lift (leg.at (e + z • d)) i) (atZero leg.recoil i) := by
  let v := PowerSeries.coeff 1 (leg.recoil i)
  refine ⟨e.1 * v + leg.shift e i, d.1 * v + leg.shift d i, fun z => ?_⟩
  refine ⟨leg.at (e + z • d) i, rfl, leg.constant_coeff _ _, ?_⟩
  rw [leg.linear_coeff]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, v]
  ring

private def shiftFirst : HardResponseCoords K ι →ₗ[K] (ι → K) :=
  (LinearMap.fst K (ι → K) (ι → K)).comp (LinearMap.snd K K ((ι → K) × (ι → K)))

private def shiftLast : HardResponseCoords K ι →ₗ[K] (ι → K) :=
  (LinearMap.snd K (ι → K) (ι → K)).comp (LinearMap.snd K K ((ι → K) × (ι → K)))

theorem parent_zero_direction : parent (0 : ι → K) = 0 := by
  funext i
  simp [parent, soft]

theorem lineVec_eq_parent (k d : ι → K) :
    lineVec k d = constVec k + parent d := by
  funext i
  simp [lineVec, constVec, parent, soft]

theorem lineVec_zero_direction (k : ι → K) : lineVec k 0 = constVec k := by
  simp [lineVec_eq_parent, parent_zero_direction]

def hardResponseWord (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) : List (HardResponseLeg K ι) :=
  ⟨l, shiftFirst⟩ :: (M.map (fun w => ⟨w, 0⟩) ++ [⟨r, shiftLast⟩])

private theorem hardResponseWord_recoil (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) : (hardResponseWord l M r).map HardResponseLeg.recoil = hardWord l M r := by
  simp [hardResponseWord, hardWord, List.map_map, Function.comp_def]

theorem hardResponseWord_at_one (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) (u v : ι → K) :
    (hardResponseWord l M r).map (fun leg => leg.at (1, u, v)) =
      hardWord (l + parent u) M (r + parent v) := by
  simp [hardResponseWord, hardWord, HardResponseLeg.at, shiftFirst, shiftLast, List.map_map,
    Function.comp_def, parent_zero_direction]

theorem hardResponseWord_at_zero (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) (u v : ι → K) :
    (hardResponseWord l M r).map (fun leg => leg.at (0, u, v)) =
      hardWord (lineVec (atZero l) u) (M.map fun k => constVec (atZero k)) (lineVec (atZero r) v) := by
  simp [hardResponseWord, hardWord, HardResponseLeg.at, shiftFirst, shiftLast, List.map_map,
    Function.comp_def, lineVec_eq_parent, parent_zero_direction]

variable [Fintype ι] [DecidableEq ι]

def hardResponseNumer (G : Matrix ι ι K) (c : ℕ)
    (legs : List (HardResponseLeg K ι)) (e : HardResponseCoords K ι) : LaurentSeries K :=
  numer (metric G) ((rootedHard c legs).map (fun leg => lift (leg.at e)))

theorem hardResponseNumer_eq (G : Matrix ι ι K) (c : ℕ)
    (legs : List (HardResponseLeg K ι)) (e : HardResponseCoords K ι) :
    hardResponseNumer G c legs e =
      numer (metric G) ((rootedHard c (legs.map fun leg => leg.at e)).map lift) := by
  simp [hardResponseNumer, rootedHard_map, List.map_map, Function.comp_def]

theorem hardResponseNumer_jet_on_line {G : Matrix ι ι K} {p q : ι → K}
    {l r : ι → PowerSeries K} {M : List (ι → PowerSeries K)}
    (h : AdjacentPhysical G p q l M r) (c : ℕ) (e d : HardResponseCoords K ι) :
    RegularJet (fun z => hardResponseNumer G c (hardResponseWord l M r) (e + z • d))
      (numer (Matrix.toBilin' G) ((rootedHard c (hardWord l M r)).map atZero)) := by
  let W := rootedHard c (hardResponseWord l M r)
  have hW : W.map HardResponseLeg.recoil = rootedHard c (hardWord l M r) := by
    simpa only [rootedHard_map] using congrArg (rootedHard c) (hardResponseWord_recoil l M r)
  have hlength : W.length = (rootedHard c (hardWord l M r)).length := by
    simpa only [List.length_map] using congrArg List.length hW
  have hU : IntervalUnits G (fun leg : HardResponseLeg K ι => atZero leg.recoil) W (W.length - 2) := by
    intro w hw h3 hlen ho
    have hin : w.map HardResponseLeg.recoil <:+: rootedHard c (hardWord l M r) := by
      rw [← hW]
      exact hw.map _
    have hu := h.rootedHard_intervalUnits c (w.map HardResponseLeg.recoil) hin
      (by simpa only [List.length_map] using h3)
      (by simpa only [hlength, List.length_map] using hlen)
      (by simpa only [List.length_map] using ho)
    simpa only [List.map_map, Function.comp_def] using hu
  have hW' : W.map (fun leg => atZero leg.recoil) = (rootedHard c (hardWord l M r)).map atZero := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map atZero) hW
  rw [← hW']
  let momentum (leg : HardResponseLeg K ι) (z : K) : ι → LaurentSeries K := lift (leg.at (e + z • d))
  let endpoint (leg : HardResponseLeg K ι) : ι → K := atZero leg.recoil
  have hj : RegularJet (fun z => numer (metric G) (W.map (fun leg => momentum leg z)))
      (numer (Matrix.toBilin' G) (W.map endpoint)) :=
    CayleyJetRecursion.numerator_jet (K := K) (ι := ι) (α := HardResponseLeg K ι) G momentum endpoint
      (fun leg i => leg.jet_on_line e d i) W hU
  change RegularJet (fun z => numer (metric G) (W.map (fun leg => momentum leg z)))
    (numer (Matrix.toBilin' G) (W.map endpoint))
  exact hj

theorem hardResponseNumer_jet [CharZero K] {G : Matrix ι ι K} {p q : ι → K}
    {l r : ι → PowerSeries K} {M : List (ι → PowerSeries K)}
    (h : AdjacentPhysical G p q l M r) (c : ℕ) :
    ∃ (b : K) (D : HardResponseCoords K ι →ₗ[K] K), ∀ e,
      Jet (hardResponseNumer G c (hardResponseWord l M r) e)
        (numer (Matrix.toBilin' G) ((rootedHard c (hardWord l M r)).map atZero)) (b + D e) :=
  affine_jet_on_lines _ _ (hardResponseNumer_jet_on_line h c)

end Response

end
end PionProjection.DoubleSoft
