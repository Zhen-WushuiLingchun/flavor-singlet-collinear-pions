import YMEYM.Round8Supplement
import YMEYM.PionProjectionEndpoint

set_option autoImplicit false

namespace PionProjection.TracePair

noncomputable section

open YMEYM

/-- The generic specialization of the accepted two-anchor conversion.
The witness uses the earlier conversion; the independent assembly module does not import this file. -/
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

theorem tracePairWitness : TracePairWitnessContract := by
  intro n i j i' j' hn he hi₁ hi₂ hj₁ hj₂ hij hi'₁ hi'₂ hj'₁ hj'₂ hi'j'
  have hlabels (r : ℕ) : r ∈ List.range' 1 n ↔ 1 ≤ r ∧ r ≤ n := by
    rw [List.mem_range'_1]
    omega
  exact (generic_identity hn he _ List.nodup_range' (List.length_range' ..) hlabels i j
    ((hlabels i).mpr ⟨hi₁, hi₂⟩) ((hlabels j).mpr ⟨hj₁, hj₂⟩) hij).trans
    (generic_identity hn he _ List.nodup_range' (List.length_range' ..) hlabels i' j'
      ((hlabels i').mpr ⟨hi'₁, hi'₂⟩) ((hlabels j').mpr ⟨hj'₁, hj'₂⟩) hi'j').symm

#print axioms tracePairWitness

end
end PionProjection.TracePair

