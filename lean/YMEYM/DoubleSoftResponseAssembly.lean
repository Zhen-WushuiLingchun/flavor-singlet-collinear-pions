import YMEYM.DoubleSoftOperators
import YMEYM.DoubleSoftResponseCancellation
import YMEYM.DoubleSoftResponseJet
import YMEYM.DoubleSoftResponseWeights
import YMEYM.CayleyFunctorial

/-! Derivation of the general two-operator response from the exceptional-root
formula. Each exceptional word is completed to a conserved word before it is
transported to the fixed dependent root. -/

set_option autoImplicit false
universe u v

namespace PionProjection.DoubleSoft
noncomputable section
open YMEYM CayleyTrees CayleyTwoJet ChiralSoftRegular CayleyCollinearInterpolation

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]

private def firstPerturb : (ι → K) →ₗ[K] HardResponseCoords K ι :=
  (LinearMap.inr K K ((ι → K) × (ι → K))).comp (LinearMap.inl K (ι → K) (ι → K))

private def lastPerturb : (ι → K) →ₗ[K] HardResponseCoords K ι :=
  (LinearMap.inr K K ((ι → K) × (ι → K))).comp (LinearMap.inr K (ι → K) (ι → K))

omit [Field K] [Fintype ι] [DecidableEq ι] in
private theorem hard_dropLast (l r : ι → PowerSeries K) (M : List (ι → PowerSeries K)) :
    (hardWord l M r).dropLast = l :: M := by
  change ((l :: M) ++ [r]).dropLast = l :: M
  exact List.dropLast_concat

private theorem completed_hard_conservation {l r : ι → PowerSeries K}
    {M : List (ι → PowerSeries K)} {p q : ι → K}
    (h : (hardWord l M r).sum + parent p + parent q = 0)
    (s t : ι → K) (hst : s + t = p + q) :
    (hardWord (l + parent s) M (r + parent t)).sum = 0 := by
  have hparents : parent s + parent t = parent p + parent q := by
    rw [← parent_add_eq, hst, parent_add_eq]
  simp only [hardWord, List.sum_cons, List.sum_append, List.sum_nil, add_zero] at h ⊢
  calc
    _ = l + (M.sum + r) + (parent s + parent t) := by abel
    _ = 0 := by rw [hparents, ← add_assoc, h]

private theorem conserved_hard_numerator (G : Matrix ι ι K) (w : List (ι → PowerSeries K))
    (he : w.length % 2 = 0) (hc : w.sum = 0) (c : ℕ) :
    numer (metric G) ((rootedHard c w).map lift) = numer (metric G) (w.dropLast.map lift) := by
  have hsum : (w.map lift).sum = 0 := by
    rw [lift_sum, hc, CayleyCollinearDomain.lift_zero]
  simpa only [rootedHard, List.map_dropLast, List.map_rotate] using
    numer_rotate_conserved (metric G) (w.map lift) (by simpa only [List.length_map] using he)
      hsum (c + 1)

private theorem hard_response_origin (G : Matrix ι ι K) (c : ℕ)
    (l r : ι → PowerSeries K) (M : List (ι → PowerSeries K)) :
    ∃ A : K, hardResponseNumer G c (hardResponseWord l M r) 0 = constant A := by
  change ∃ A : K, hardResponseNumer G c (hardResponseWord l M r) (0, 0, 0) = constant A
  rw [hardResponseNumer_eq, hardResponseWord_at_zero, lineVec_zero_direction, lineVec_zero_direction]
  let endpoints := atZero l :: (M.map atZero ++ [atZero r])
  have he : hardWord (constVec (atZero l)) (M.map fun x => constVec (atZero x))
      (constVec (atZero r)) = endpoints.map constVec := by
    simp [endpoints, hardWord, List.map_map, Function.comp_def]
  rw [he, rootedHard_map, List.map_map]
  refine ⟨numer (Matrix.toBilin' G) (rootedHard c endpoints), ?_⟩
  exact CayleyFunctorial.numer_map constant G (rootedHard c endpoints)

private theorem jet_shift {P : Type*} [AddCommGroup P] [Module K P]
    (N : P → LaurentSeries K) (A : K) (D : P →ₗ[K] K)
    (hJ : ∀ e, Jet (N e) A (D e)) (e d : P) : Jet (N (e + d) - N e) 0 (D d) := by
  simpa only [map_add, sub_self, add_sub_cancel_left] using (hJ (e + d)).sub (hJ e)

private theorem jet_linear_series (d : K) :
    Jet (inclusion (PowerSeries.X * PowerSeries.C d)) 0 d := by
  refine ⟨_, rfl, ?_, ?_⟩ <;> simp

private theorem jet_second_order_series (E : PowerSeries K) :
    Jet (inclusion (PowerSeries.X ^ 2 * E)) 0 0 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp
  · rw [PowerSeries.coeff_one_mul]
    simp

set_option maxHeartbeats 1500000 in
/-- The general response comes from G1 and the regular hard numerator at the
chosen dependent root. All directions in the two operators use that root. -/
theorem g2_of_g1 (first : G1Contract.{u, v}) : G2Contract.{u, v} := by
  intro K _ _ ι _ _ G p q l M r c h
  dsimp only
  let B := metric G
  let B₀ := Matrix.toBilin' G
  let a := lift (parent p)
  let b := lift (parent q)
  let kL := atZero r
  let kR := atZero l
  let P := p + q
  let uL := angularDir B₀ kL p q
  let uR := angularDir B₀ kR q p
  let A := numer B₀ ((rootedHard c (hardWord l M r)).map atZero)
  let legs := hardResponseWord l M r
  let N := hardResponseNumer G c legs
  let e₀ : HardResponseCoords K ι := (1, 0, 0)
  obtain ⟨γ, D, hJ⟩ := hardResponseNumer_jet h c
  change ∀ e, Jet (N e) A (γ + D e) at hJ
  obtain ⟨A', hNzero⟩ := hard_response_origin G c l r M
  change N 0 = constant A' at hNzero
  have hγ : γ = 0 := by
    have hz := (jet_constant A')
    rw [← hNzero] at hz
    simpa only [map_zero, add_zero] using ((hJ 0).unique hz).2
  simp only [hγ, zero_add] at hJ
  let DL := D.comp lastPerturb
  let DR := D.comp firstPerturb
  let correction := DL uL / B₀ kL P + DR uR / B₀ kR P
  have hN0 (s t : ι → K) : N (0, s, t) =
      numer B ((rootedHard c (hardWord (lineVec kR s) (M.map fun x => constVec (atZero x))
        (lineVec kL t))).map lift) := by
    simp only [N, legs, hardResponseNumer_eq, hardResponseWord_at_zero, B, kR, kL]
  have hN1 (s t : ι → K) : N (1, s, t) =
      numer B ((rootedHard c (hardWord (l + parent s) M (r + parent t))).map lift) := by
    simp only [N, legs, hardResponseNumer_eq, hardResponseWord_at_one, B]
  have hangularL := hJ (lastPerturb uL)
  change Jet (N (0, 0, uL)) A (DL uL) at hangularL
  rw [hN0, lineVec_zero_direction] at hangularL
  have hangularR := hJ (firstPerturb uR)
  change Jet (N (0, uR, 0)) A (DR uR) at hangularR
  rw [hN0, lineVec_zero_direction] at hangularR
  have heven (s t : ι → PowerSeries K) : (hardWord s M t).length % 2 = 0 := by
    rw [CayleyCollinearDomain.hardWord_length]
    have := h.even
    omega
  have hbase : N e₀ = numer B ((rootedHard c (hardWord l M r)).map lift) := by
    rw [show N e₀ = N (1, 0, 0) from rfl, hN1, parent_zero_direction, add_zero, add_zero]
  have hcompleted (s t : ι → K) (hst : s + t = P) :
      N (1, s, t) = numer B (((l + parent s) :: M).map lift) := by
    rw [hN1, conserved_hard_numerator G _ (heven _ _) (completed_hard_conservation h.cons s t hst) c,
      hard_dropLast]
  have hNL : N (1, 0, P) = numer B ((l :: M).map lift) := by
    rw [hcompleted 0 P (zero_add _), parent_zero_direction, add_zero]
  have hNR : N (1, P, 0) = numer B ((M ++ [r]).map lift) := by
    let w := hardWord (l + parent P) M (r + parent 0)
    have hc := completed_hard_conservation h.cons P 0 (add_zero _)
    calc
      _ = numer B ((rootedHard c w).map lift) := hN1 P 0
      _ = numer B ((rootedHard 0 w).map lift) :=
        (conserved_hard_numerator G w (heven _ _) hc c).trans
          (conserved_hard_numerator G w (heven _ _) hc 0).symm
      _ = _ := by simp only [w, hardWord, rootedHard_zero_cons, parent_zero_direction, add_zero]
  have hNC : N (1, p, q) = numer B (((l + parent p) :: M).map lift) := hcompleted p q rfl
  have hG1 := first K ι G p q l M r h
  dsimp only at hG1
  obtain ⟨hDenL, hDenR, E, hactual⟩ := hG1
  have htwo : (2 : LaurentSeries K) ≠ 0 := by
    intro hzero
    have hconst : constant (2 : K) = constant 0 := by
      simpa only [map_ofNat, map_zero] using hzero
    exact two_ne_zero ((constant (K := K)).injective hconst)
  have hLead := (a1 (LaurentSeries K) (ι → LaurentSeries K) B (lift r) (lift l) (lift r) a b).1
    htwo hDenL hDenR
  let WL := weightL B (lift r) a b
  let WR := weightR B (lift l) a b
  obtain ⟨sL, hWL⟩ := normalized_weight_jet G r p q q h.domain.right
  obtain ⟨sR, hWR⟩ := normalized_weight_jet G l p q p h.domain.left
  change Jet WL (B₀ kL q / B₀ kL P) sL at hWL
  change Jet WR (B₀ kR p / B₀ kR P) sR at hWR
  have hΔL := jet_shift N A D hJ e₀ (lastPerturb P)
  have hΔR := jet_shift N A D hJ e₀ (firstPerturb P)
  have hΔC := jet_shift N A D hJ e₀ (firstPerturb p + lastPerturb q)
  have hLp : e₀ + lastPerturb P = (1, 0, P) := by simp [e₀, lastPerturb]
  have hRp : e₀ + firstPerturb P = (1, P, 0) := by simp [e₀, firstPerturb]
  have hCp : e₀ + (firstPerturb p + lastPerturb q) = (1, p, q) := by
    simp [e₀, firstPerturb, lastPerturb]
  rw [hLp] at hΔL
  rw [hRp] at hΔR
  rw [hCp, map_add] at hΔC
  change Jet (N (1, 0, P) - N e₀) 0 (DL P) at hΔL
  change Jet (N (1, P, 0) - N e₀) 0 (DR P) at hΔR
  change Jet (N (1, p, q) - N e₀) 0 (DR p + DL q) at hΔC
  have hcancel : DL P * (B₀ kL q / B₀ kL P) + DR P * (B₀ kR p / B₀ kR P) -
      (DR p + DL q) + correction = 0 :=
    weighted_response_cancellation B₀ kL kR p q DL DR h.domain.right h.domain.left
  have hsum := (((((hWL.mul hΔL).add (hWR.mul hΔR)).sub hΔC).add
    (jet_linear_series correction)).add (jet_second_order_series E))
  have hzero : Jet (WL * (N (1, 0, P) - N e₀) + WR * (N (1, P, 0) - N e₀) -
      (N (1, p, q) - N e₀) + inclusion (PowerSeries.X * PowerSeries.C correction) +
      inclusion (PowerSeries.X ^ 2 * E)) 0 0 := by
    simpa only [mul_zero, zero_add, add_zero, sub_zero, hcancel] using hsum
  change actual G p q l M r = WL * numer B ((l :: M).map lift) +
    WR * numer B ((M ++ [r]).map lift) - numer B (((l + parent p) :: M).map lift) +
      inclusion (PowerSeries.X ^ 2 * E) at hactual
  have hident : actual G p q l M r + leading B (lift r) (lift l) a b * N e₀ +
      inclusion (PowerSeries.X * PowerSeries.C correction) =
      WL * (N (1, 0, P) - N e₀) + WR * (N (1, P, 0) - N e₀) -
      (N (1, p, q) - N e₀) + inclusion (PowerSeries.X * PowerSeries.C correction) +
      inclusion (PowerSeries.X ^ 2 * E) := by
    rw [hactual, hLead, hNL, hNR, hNC]
    change WL * _ + WR * _ - _ + _ + (1 - WL - WR) * N e₀ + _ = _
    ring
  rw [← hident, hbase] at hzero
  obtain ⟨E', hE'⟩ := hzero.order_two
  exact ⟨A, DL uL, DR uR, E', hangularL, hangularR, hE'⟩

end
end PionProjection.DoubleSoft
