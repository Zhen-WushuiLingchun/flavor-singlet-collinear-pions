import YMEYM.DoubleSoftG1Axes
import YMEYM.DoubleSoftG1AxisRegular
import YMEYM.DoubleSoftG1Compare
import YMEYM.DoubleSoftG1Recoil

/-! First-order Adler comparison at soft splittings where both auxiliary axes are regular. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft.G1
noncomputable section

open YMEYM CayleyTwoJet CayleyTrees ChiralSoftRegular CayleyCollinearInterpolation CayleyCollinearDomain

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
local notation "Vₛ" => ι → PowerSeries K

private theorem snoc {α : Type*} (w : List α) (h : w ≠ []) : ∃ T x, w = T ++ [x] :=
  List.reverseRecOn w (fun hn => False.elim (hn rfl)) (fun T x _ _ => ⟨T,x,rfl⟩) h

theorem psi_zero_of_good (G : Matrix ι ι K) (p q : ι → K) (l : Vₛ) (M : List Vₛ) (r : Vₛ)
    (symm : ∀ i j, G i j = G j i) (hM : 2 ≤ M.length) (heven : M.length % 2 = 0)
    (hc : (hardWord l M r).sum + parent p + parent q = 0)
    (hn : ∀ x ∈ hardWord l M r, seriesMetric G x x = 0)
    (D : PositionalDomain G (p+q) l M r)
    (hLu : Matrix.toBilin' G (atZero l) p ≠ 0) (hLv : Matrix.toBilin' G (atZero l) q ≠ 0)
    (hRu : Matrix.toBilin' G (atZero r) p ≠ 0) (hRv : Matrix.toBilin' G (atZero r) q ≠ 0) :
    Jet (psi G l M r (parent p)) 0 0 := by
  obtain ⟨T, x, rfl⟩ := snoc M (by intro h; simp [h] at hM)
  have hx := hn x (by simp [hardWord])
  have hr := hn r (by simp [hardWord])
  have hp := last_pair G (p+q) l T x r D hM symm hx hr
  have A := axisHardData G p q l T x r symm hc hn hp
  let xu := axisXU G x r p
  let ru := axisRU G x r p
  let xv := axisXV G x r p
  let rv := axisRV G x r p
  let lu := freezeHard l
  let Mu := T.map freezeHard ++ [xu]
  let Mv := T ++ [xv]
  have hMu : Mu.map atZero = (T++[x]).map atZero := by
    simp only [Mu, xu, List.map_append, List.map_map, List.map_cons, List.map_nil,
      Function.comp_def, atZero_freezeHard, A.zeroXU]
  have hMv : Mv.map atZero = (T++[x]).map atZero := by
    simp only [Mv, xv, List.map_append, List.map_cons, List.map_nil, A.zeroXV]
  have Du : PositionalDomain G p lu Mu ru :=
    positionalTransport G (p+q) p l (T++[x]) r lu Mu ru D (atZero_freezeHard l) hMu A.zeroRU
      (by simpa only [lu, atZero_freezeHard] using hLu) (by simpa only [ru, A.zeroRU] using hRu)
  have Dv : PositionalDomain G q l Mv rv :=
    positionalTransport G (p+q) q l (T++[x]) r l Mv rv D rfl hMv A.zeroRV hLv
      (by simpa only [rv, A.zeroRV] using hRv)
  have squareRu := shiftedSquare_ne G symm ru p
    (A.nullU ru (by change ru ∈ hardWord lu Mu ru; simp [hardWord])) Du.right
  have squareLu := shiftedSquare_ne G symm lu p
    (A.nullU lu (by change lu ∈ hardWord lu Mu ru; simp [hardWord])) Du.left
  have squareRv := shiftedSquare_ne G symm rv q
    (A.nullV rv (by change rv ∈ hardWord l Mv rv; simp [hardWord])) Dv.right
  have squareLv := shiftedSquare_ne G symm l q (A.nullV l (by simp [hardWord])) Dv.left
  have hcu : (hardWord lu Mu ru).sum + parent p + (0 : Vₛ) = 0 := by
    simpa only [add_zero] using A.consU
  have hcv : (hardWord l Mv rv).sum + (0 : Vₛ) + parent q = 0 := by
    simpa only [add_zero] using A.consV
  obtain ⟨puL, puR⟩ := hard_except_props G lu Mu ru (parent p) 0 hcu
  obtain ⟨pvL, pvR⟩ := hard_except_props G l Mv rv 0 (parent q) hcv
  rw [lift_zero, add_zero] at puL puR pvL pvR
  have huLen : Mu.length = (T++[x]).length := by simp [Mu]
  have hvLen : Mv.length = (T++[x]).length := by simp [Mv]
  have huEven : Mu.length % 2 = 0 := huLen ▸ heven
  have hvEven : Mv.length % 2 = 0 := hvLen ▸ heven
  have heU : ((hardWord lu Mu ru).map atZero).sum = 0 := by
    rw [zero_sum]
    simpa only [zero_add_vec, zero_parent, add_zero, atZero_zero] using congrArg atZero A.consU
  have hregU := regFront G p lu Mu ru Du huEven heU (puL.symm ▸ squareRu) (puR.symm ▸ squareLu)
  have hregV := regBack G q l Mv rv Dv hvEven (pvL.symm ▸ squareRv) (pvR.symm ▸ squareLv)
  have uJet := psi_axisU G p lu Mu ru (huLen ▸ hM)
    huEven A.consU A.nullU squareRu squareLu hregU
  have vJet := psi_axisV G q l Mv rv (hvLen ▸ hM)
    hvEven A.consV A.nullV squareRv squareLv
    (by simpa only [List.map_append, List.map_singleton, lift_zero] using hregV)
  let fixed (k : Vₛ) := corners k (freezeHard k) k (atZero_freezeHard k) rfl
    (by rw [first_freezeHard, zero_add])
  let lc := fixed l
  let Mc := T.map fixed ++ [corners x xu xv A.zeroXU A.zeroXV A.firstX]
  let rc := corners r ru rv A.zeroRU A.zeroRV A.firstR
  let ac := corners (parent p) (parent p) (0 : Vₛ) rfl
    (by rw [zero_parent, atZero_zero]) (by rw [first_zero, add_zero])
  have hDa : PositionalDomain G (p+q) lc.reference (Mc.map Leaf.reference) rc.reference := by
    simpa only [lc, Mc, rc, fixed, corners, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.map_id'] using D
  have acJ (i : ι) : FamilyJet cornerSlopes (fun t => inclusion (ac.series t i)) 0 := by
    simpa only [ac, corners, zero_parent, Pi.zero_apply] using ac.jet i
  have constZero : constVec (0 : ι → K) = 0 := by funext i; simp [constVec]
  obtain ⟨C, hC⟩ := psiFamilyJet G (p+q) lc Mc rc ac.series acJ hDa
  have all : Jet (psi G (lc.series 0) (Mc.map fun k => k.series 0) (rc.series 0) (ac.series 0)) 0 0 := by
    apply corner_jet hC
    · simpa [lc, Mc, rc, ac, fixed, corners, lu, Mu, List.map_map, Function.comp_def] using uJet
    · simpa [lc, Mc, rc, ac, fixed, corners, Mv, List.map_map, Function.comp_def] using vJet
    · simpa [lc, Mc, rc, ac, fixed, corners, List.map_map, Function.comp_def, constZero] using
        constantPsi_zeroSlope G (p+q) l (T++[x]) r D
  simpa [lc, Mc, rc, ac, fixed, corners, List.map_map, Function.comp_def] using all

end
end PionProjection.DoubleSoft.G1
