import Mathlib.RingTheory.LaurentSeries
import YMEYM.PureL6Reroot20261019
import YMEYM.ActualPlanarBG20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.PureCayleyKernelBridge20261018

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-pure-l6-reroot-20261019/PureL6RerootPhysical20261019.lean`.
Original SHA-256 `d3728e426bb17f2418d76fe12a0638587bf1fb6c20c0c6db79f17693aef2f2de`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

namespace YMEYM.PureL6Reroot20261019

open ActualPlanarBG20261015 ArcWordVertex20261015 ActualArcEulerOddSplits20261015
open PureCayleyKernelBridge20261018

noncomputable section

open scoped Classical BigOperators

variable {K α ι : Type*} [Field K] [Fintype ι]

variable (g : ι→ι→K) (ii half third : K) (k : ι→α→K)

local notation "T" => actualAmputatedTreeSum g ii half third k (quadraticInverse g k)

theorem block_rotate (P : List α) (n : ℕ) : blockMomentum k (P.rotate n)=blockMomentum k P := by
  funext mu
  simp only [blockMomentum,List.map_rotate]
  exact (List.rotate_perm _ n).sum_eq

theorem actual_tail_rotate_one (P : List α) (hc : blockMomentum k P=0) :
    T P.tail=T (P.rotate 1).tail := by
  cases P with
  | nil => simp only [List.rotate_nil]
  | cons a P =>
    cases P with
    | nil => simp
    | cons b u =>
      simpa only [List.tail_cons,List.rotate_cons_succ,List.rotate_zero,List.cons_append] using
        actual_quadratic_adjacent_reroot g ii half third k a b u hc

theorem actual_tail_rotate (P : List α) (n : ℕ) (hc : blockMomentum k P=0) :
    T P.tail=T (P.rotate n).tail := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : blockMomentum k (P.rotate n)=0 := (block_rotate k P n).trans hc
    simpa only [List.rotate_rotate] using
      ih.trans (actual_tail_rotate_one g ii half third k (P.rotate n) hn)

theorem actual_tail_isRotated (P Q : List α) (hc : blockMomentum k P=0) (hr : P~rQ) :
    T P.tail=T Q.tail := by
  obtain ⟨n,rfl⟩ := hr
  exact actual_tail_rotate g ii half third k P n hc

theorem actual_quadratic_cyclic (P Q : List α) (hp : P≠[])
    (hc : blockMomentum k P=0) (hr : P~rQ) : T P.dropLast=T Q.dropLast := by
  have hq : Q≠[] := fun eq => hp (List.length_eq_zero_iff.mp (by simpa only [eq,List.length_nil] using hr.perm.length_eq))
  let Pr := P.getLast hp::P.dropLast
  let Qr := Q.getLast hq::Q.dropLast
  have hPr : Pr~rP := List.IsRotated.cons_getLast_dropLast P hp
  have hQr : Qr~rQ := List.IsRotated.cons_getLast_dropLast Q hq
  have hc' : blockMomentum k Pr=0 := by
    calc
      _ = blockMomentum k P := by
        funext mu
        exact (hPr.perm.map (k mu)).sum_eq
      _ = 0 := hc
  exact actual_tail_isRotated g ii half third k Pr Qr hc' (hPr.trans (hr.trans hQr.symm))

end

end YMEYM.PureL6Reroot20261019

