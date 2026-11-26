import YMEYM.PionProjectionEndpointChart
import YMEYM.PionProjectionTransport
import YMEYM.PionProjectionWords

/-! The frozen equal-split endpoint statement. -/

set_option autoImplicit false

namespace PionProjection
noncomputable section

open YMEYM Matrix

/-- The complete two-anchor conversion in the generic function field. -/
private theorem generic_identity {n : ℕ} (hn : 4 ≤ n) (he : n % 2 = 0)
    (W : List ℕ) (hW : W.Nodup) (hlen : W.length = n)
    (hlabels : ∀ r, r ∈ W ↔ 1 ≤ r ∧ r ≤ n)
    (i j : ℕ) (hi : i ∈ W) (hj : j ∈ W) (hij : i ≠ j) :
    rawYM n i j W = (-1 : Func n)^(n/2) * genericPions n W := by
  have hsum : TensorGenerators275.mom (q n) W = 0 := by
    exact chartLeg_sum_word_zero (Func n) W hW
      (fun d => (hlabels _).2 ⟨by omega, by have := d.isLt; omega⟩) ((hlabels n).2 ⟨by omega, le_rfl⟩)
  have hproper (r : ℕ) (I : List ℕ) (hI : I <:+: W.rotate r) (h₂ : 2 ≤ I.length)
      (hupper : I.length + 2 ≤ W.length) :
      CayleyTrees.prop (Matrix.toBilin' (gram n)) (I.map (q n)) ≠ 0 := by
    apply genericChannelsContract n I hn ((List.nodup_rotate.mpr hW).sublist hI.sublist) _ h₂ (by omega)
    intro a ha
    exact (hlabels a).1 (List.mem_rotate.mp (hI.sublist.subset ha))
  have h := symmetricProjectedTree (gram n) (mappedGram_symm (algebraMap (Base n) (Func n)))
    (q n) i j W (by omega) hW hi hj hij (by omega)
    (fun a ha => chartLeg_null (algebraMap (Base n) (Func n)) hn a ((hlabels a).1 ha).1 ((hlabels a).1 ha).2)
    hsum hproper
  simpa only [rawYM, genericPions, hlen] using h

theorem endpointContract : EndpointContract := by
  intro K _ _ V _ _ B n rho i j k P hn he hρ hi₁ hi₂ hj₁ hj₂ hij hB hk hP hcons hreg
  let W := [1] ++ rho ++ [n-1,n]
  let x := DiskSource.endpointLegN K k P n
  let ev := endpointEval n B k P
  obtain ⟨hnd, hlen, hlabels⟩ := endpointWord_data hn hρ
  have hword : W.map x = DiskSource.diskWord K k P rho := endpointWord_map hn hρ k P
  have hroot : W.dropLast.map x = (DiskSource.diskWord K k P rho).dropLast := by
    rw [List.map_dropLast, hword]
  have hregular : DiskSource.RegularWord B (W.dropLast.map x) := by rwa [hroot]
  have hC : RegularAt ev (genericPions n W) (DiskSource.Cvec B k P n rho) := by
    unfold genericPions
    rw [DiskSource.Cvec_eq_amplitude, CayleyTrees.amplitude, CayleyTrees.amplitude,
      ← List.map_dropLast, ← hroot]
    exact cayleyNumer_regular ev (Matrix.toBilin' (gram n)) B (q n) x
      (endpoint_pairs_regular hn B k P hB hk hP hcons) W.dropLast
      (properOdd_of_regularWord B x W.dropLast hregular)
  change RegularAt ev (rawYM n i j W) ((-1 : K)^(n/2) * DiskSource.Cvec B k P n rho) ∧
    RegularAt ev (genericPions n W) (DiskSource.Cvec B k P n rho)
  refine ⟨?_, hC⟩
  rw [generic_identity hn he W hnd hlen hlabels i j ((hlabels i).2 ⟨hi₁, by omega⟩)
    ((hlabels j).2 ⟨hj₁, by omega⟩) hij]
  exact ((regularAt_one (ev := ev)).neg.pow _).mul hC

end
end PionProjection
