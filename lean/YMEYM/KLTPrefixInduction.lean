import YMEYM.KLTPrefixTerms

namespace PionProjection.KLTResidue
open YMEYM DiskPeriodBG

private theorem splitHead {x : ℕ} {X : List ℕ} {p : List ℕ × List ℕ}
    (hp : p ∈ decomp2 (x::X)) : x::p.1.tail = p.1 := by
  obtain ⟨hn, _, he⟩ := decomp2_spec _ _ hp
  cases e : p.1 with
  | nil => exact (hn e).elim
  | cons j t =>
    rw [e, List.cons_append] at he
    simp [(List.cons.inj he).1]

theorem markedNumerator {K : Type*} [Field K] [CharZero K] (s : ℕ → ℕ → K)
    (a : ℕ) (U V X Y : List ℕ) (x : ℕ) (pVU : V.Perm U)
    (nd : ((a::U) ++ X).Nodup) (fresh : x ∉ X) (hi : sA s (a::U) = 0)
    (reg : MarkedRegular s ((a::U) ++ X) (a::U))
    (ih : ∀ (T W : List ℕ), T.length < X.length → T <+: X →
      RegularAt (tabEval s) (sA genTable (a::U) * (phi genTable ((a::U)++T) ((a::V)++W)).1)
        ((numer s (a::U) (a::V)).1 * (phi s (x::T) (x::W)).1)) :
    RegularAt (tabEval s)
      (sA genTable (a::U) * (numer genTable ((a::U)++X) ((a::V)++Y)).1)
      ((numer s (a::U) (a::V)).1 * (numer s (x::X) (x::Y)).1) := by
  let M := (numer s (a::U) (a::V)).1
  let f := fun T Z W E : List ℕ => M * ((phi s (x::T) (x::W)).1 * (phi s Z E).1)
  have h := regularAt_list_sum (ev := tabEval s) (decomp2 ((a::U)++X)) _ _ (fun p hp =>
    regularAt_list_sum (ev := tabEval s) (decomp2 ((a::V)++Y)) _ _ (fun q hq =>
      markedTerm s a U V X Y x pVU nd hi reg p q hp hq ih))
  have eq := collapseSum (a::U) (a::V) X Y x (by simp) (by simp) f
  change _ = ((decomp2 (x::X)).map fun p => ((decomp2 (x::Y)).map fun q =>
      f p.1.tail p.2 q.1.tail q.2).sum).sum at eq
  rw [eq] at h
  have simpler :
      ((decomp2 (x::X)).map fun p => ((decomp2 (x::Y)).map fun q =>
        f p.1.tail p.2 q.1.tail q.2).sum).sum =
      M * (numer s (x::X) (x::Y)).1 := by
    rw [numHead s x X Y fresh, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    simp only [f, splitHead hp, splitHead hq]
  rw [simpler] at h
  simpa only [List.cons_append, numHead genTable a (U++X) (V++Y) (List.nodup_cons.mp nd).1,
    List.sum_map_mul_left] using h

end PionProjection.KLTResidue
