import YMEYM.BraidedPhaseDictionary111
import YMEYM.ShuffleBridge126

set_option autoImplicit false
namespace YMEYM.ActualBGFolded126
open DiskPeriodBG BraidedShuffleCoefficient102 BraidedPhaseDictionary111
open DiskKernelRows
variable {K : Type*} [Field K]
noncomputable section
local instance propDecidablePhase126 (p : Prop) : Decidable p := Classical.propDecidable p

def crossSum (s : ℕ → ℕ → K) (P U : List ℕ) : K :=
  ((invertedCrossPairs P U).map fun p => sp s p.1 p.2).sum

theorem crossSum_cons (s : ℕ → ℕ → K) (y : ℕ) (P U : List ℕ) :
    crossSum s (y :: P) U =
      (if y ∈ U then 0 else
        ((P.filter fun z => z ∈ U).map fun z => sp s y z).sum) +
        crossSum s P U := by
  by_cases hy : y ∈ U
  · simp [crossSum, invertedCrossPairs, hy]
  · simp [crossSum, invertedCrossPairs, hy, List.map_append,
      List.sum_append, List.map_map, Function.comp_def]

theorem filter_mem_append_singleton (P A : List ℕ) (x : ℕ)
    (hx : x ∉ P) :
    (P.filter fun z => z ∈ A ++ [x]) = (P.filter fun z => z ∈ A) := by
  apply List.filter_congr
  intro z hz
  have hzx : z ≠ x := by
    intro heq
    exact hx (heq ▸ hz)
  simp [List.mem_append, hzx]

theorem filter_append_last (P A : List ℕ) (x : ℕ)
    (hxP : x ∉ P) (hxA : x ∉ A) :
    ((P ++ [x]).filter fun z => z ∈ A ++ [x]) =
      (P.filter fun z => z ∈ A) ++ [x] := by
  rw [List.filter_append, filter_mem_append_singleton P A x hxP]
  simp [hxA]

theorem crossSum_append_last (s : ℕ → ℕ → K)
    (P A : List ℕ) (x : ℕ) (hxP : x ∉ P) (hxA : x ∉ A) :
    crossSum s (P ++ [x]) (A ++ [x]) =
      crossSum s P A +
        ((P.filter fun v => v ∉ A).map fun v => sp s v x).sum := by
  induction P with
  | nil =>
      simp [crossSum, invertedCrossPairs]
  | cons y P ih =>
      have hxy : y ≠ x := by
        intro heq
        exact hxP (by simp [heq])
      have hxP' : x ∉ P := by
        intro h
        exact hxP (by simp [h])
      have ih' := ih hxP'
      simp only [List.cons_append]
      by_cases hyA : y ∈ A
      · have hyAx : y ∈ A ++ [x] := List.mem_append.mpr (Or.inl hyA)
        simp only [crossSum_cons]
        simp only [if_pos hyAx, if_pos hyA, zero_add]
        simpa [hyA] using ih'
      · have hyAx : y ∉ A ++ [x] := by
          simp [List.mem_append, hyA, hxy]
        have hf := filter_append_last P A x hxP' hxA
        simp only [crossSum_cons]
        simp only [if_neg hyAx, if_neg hyA]
        rw [hf, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        rw [ih']
        simp [hyA]
        ring

theorem crossSum_append_unrouted (s : ℕ → ℕ → K)
    (P A : List ℕ) (x : ℕ) (hxA : x ∉ A) :
    crossSum s (P ++ [x]) A = crossSum s P A := by
  induction P with
  | nil => simp [crossSum, invertedCrossPairs, hxA]
  | cons y P ih =>
      simp only [List.cons_append, crossSum_cons]
      have hf : ((P ++ [x]).filter fun z => z ∈ A) =
          (P.filter fun z => z ∈ A) := by
        rw [List.filter_append]
        simp [hxA]
      rw [hf, ih]

theorem filter_right_perm_reverse (A V P : List ℕ)
    (hAV : (A ++ V).Nodup) (hP : P.Perm (A ++ V.reverse)) :
    (P.filter fun z => z ∉ A).Perm V.reverse := by
  have hparts := List.nodup_append'.mp hAV
  have hV : ∀ z ∈ V.reverse, z ∉ A := by
    intro z hzV hzA
    exact (List.disjoint_left.mp hparts.2.2) hzA
      (by simpa using hzV)
  have hAfilter : (A.filter fun z => z ∉ A) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    simp [hz]
  have hVfilter : (V.reverse.filter fun z => z ∉ A) = V.reverse := by
    apply List.filter_eq_self.mpr
    intro z hz
    exact decide_eq_true (hV z hz)
  have hf := hP.filter (fun z => z ∉ A)
  rw [List.filter_append, hAfilter, hVfilter, List.nil_append] at hf
  exact hf

/-- Moving the final routed letter from the left side of a cut to the
right side leaves the total inversion exponent of its shuffle word fixed. -/
theorem inversionExponent_move_last (s : ℕ → ℕ → K)
    (A V P : List ℕ) (x : ℕ)
    (hAVx : (A ++ [x] ++ V).Nodup)
    (hP : P.Perm (A ++ V.reverse)) :
    inversionExponent s (P ++ [x]) (A ++ [x]) V =
      inversionExponent s (P ++ [x]) A (x :: V) := by
  have hmid : (A ++ x :: V).Nodup := by
    simpa only [List.append_assoc, List.singleton_append] using hAVx
  have hcons : (x :: (A ++ V)).Nodup := List.nodup_middle.mp hmid
  have hxAV : x ∉ A ++ V := (List.nodup_cons.mp hcons).1
  have hAV : (A ++ V).Nodup := (List.nodup_cons.mp hcons).2
  have hxA : x ∉ A := by
    intro hx
    exact hxAV (List.mem_append.mpr (Or.inl hx))
  have hxV : x ∉ V := by
    intro hx
    exact hxAV (List.mem_append.mpr (Or.inr hx))
  have hxP : x ∉ P := by
    intro hx
    have hx' := hP.mem_iff.mp hx
    rw [List.mem_append] at hx'
    rcases hx' with hx' | hx'
    · exact hxA hx'
    · exact hxV (by simpa using hx')
  have hF := filter_right_perm_reverse A V P hAV hP
  have hsum :
      ((P.filter fun v => v ∉ A).map fun v => sp s v x).sum =
        (V.map fun v => sp s x v).sum := by
    calc
      _ = ((V.reverse).map fun v => sp s v x).sum :=
        (hF.map fun v => sp s v x).sum_eq
      _ = (V.map fun v => sp s v x).sum := by
        simp only [List.map_reverse, List.sum_reverse]
      _ = _ := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro v _
        exact sp_comm s v x
  unfold inversionExponent
  simp only [internalPairs, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]
  change ((internalPairs V).map fun p => sp s p.1 p.2).sum +
      crossSum s (P ++ [x]) (A ++ [x]) =
    (V.map fun v => sp s x v).sum +
      ((internalPairs V).map fun p => sp s p.1 p.2).sum +
      crossSum s (P ++ [x]) A
  rw [crossSum_append_last s P A x hxP hxA,
    crossSum_append_unrouted s P A x hxA, hsum]
  ring

end
end YMEYM.ActualBGFolded126
