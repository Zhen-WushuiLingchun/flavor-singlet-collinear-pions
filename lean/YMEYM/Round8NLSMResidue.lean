import YMEYM.Round8CayleyCut
import YMEYM.Round8ChannelPolynomials
import YMEYM.Round8YMSewing
import YMEYM.Round8Elementary

/-! Exact frozen Cayley residue interface, including the vanishing even channel. -/
set_option autoImplicit false

namespace PionProjection.Residues
noncomputable section

open YMEYM Matrix TensorGenerators275 TensorSpecialization281
open ActualVectorCutCollapsed ActualVectorCutCollapsedWords CayleyCut

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

private theorem cayley_transport {n : ℕ} (hn : 4 ≤ n) (G : Matrix σ σ K) (k : ℕ → σ → K)
    (hG : G.IsSymm) (hNull : ∀ r, 1 ≤ r → r ≤ n → dot G (k r) (k r) = 0)
    (hCons : mom k (List.range' 1 n) = 0) (xs : List (Axis n → K)) (ys : List (σ → K))
    (hs : (xs.map (fun x => pointSlots n k *ᵥ x)) = ys) :
    CayleyTrees.amplitude (Matrix.toBilin' (mappedGram (pointEval n G k))) xs =
      CayleyTrees.amplitude (Matrix.toBilin' G) ys := by
  let f : (Axis n → K) →ₗ[K] (σ → K) := Matrix.mulVecLin (pointSlots n k)
  have hB (x y : Axis n → K) : Matrix.toBilin' G (f x) (f y) =
      Matrix.toBilin' (mappedGram (pointEval n G k)) x y := by
    simp only [← Contact.dot_eq_bilin, f, Matrix.mulVecLin_apply]
    exact TensorNaturality275.dot_map (pointSlots_isometry hn G k hG hNull hCons) x y
  have hh := Contact.amplitude_isometry f _ _ hB xs
  change CayleyTrees.amplitude (Matrix.toBilin' G) (xs.map (fun x => pointSlots n k *ᵥ x)) = _ at hh
  rw [hs] at hh
  exact hh.symm

theorem nlsmResidueContract : NLSMResidueContract := by
  intro K _ _ σ _ _ G k n pre I post hc
  obtain ⟨hW, hPost, hI, hIN, hG, hNull, hCons, hCut, hReg⟩ := hc
  obtain ⟨post, root, rfl⟩ : ∃ v r, post = v ++ [r] :=
    ⟨post.dropLast, post.getLast hPost, (List.dropLast_concat_getLast hPost).symm⟩
  let T := pre ++ I ++ post
  have hW' : (T ++ [root]).Perm (List.range' 1 n) := by simpa only [T, List.append_assoc] using hW
  have hTL : T.length + 1 = n := by simpa only [List.length_append, List.length_singleton] using word_length hW'
  have hT : T.Nodup := (List.nodup_append'.mp (word_nodup hW')).1
  have hIT : I <:+: T := ⟨pre, post, by simp [T, List.append_assoc]⟩
  have hIrange : ∀ r ∈ I, 1 ≤ r ∧ r ≤ n := fun r hr => word_range hW' r (by simp [T, hr])
  have hn : 4 ≤ n := by omega
  have h0 : 0 ∉ T := fun h => by have := (word_range hW' 0 (List.mem_append_left _ h)).1; omega
  let ev := pointEval n G k
  let Q := Contact.chartLeg K n
  let H := mappedGram ev
  let BF := Matrix.toBilin' (PionProjection.gram n)
  let BK := Matrix.toBilin' H
  have hGram : (Contact.ringAt ev).RelM (PionProjection.gram n) H :=
    fun r s => (Contact.ringAt_iff ev).mpr (regular_gram_entry ev r s)
  have hq (r : ℕ) : (Contact.ringAt ev).RelV (q n r) (Q r) := fun s =>
    (Contact.ringAt_iff ev).mpr (regular_chartLeg ev r s)
  have hPair (r s : ℕ) : RegularAt ev (BF (q n r) (q n s)) (BK (Q r) (Q s)) := by
    simpa only [BF, BK, ← Contact.dot_eq_bilin] using
      (Contact.ringAt_iff ev).mp (rel_dot hGram (hq r) (hq s))
  have hMass {X : List ℕ} (hX : X <:+: T) : wordMass BK Q X = dot G (mom k X) (mom k X) := by
    unfold wordMass
    rw [prop_dot]
    exact cutMass_chart hn G k hG hNull hCons X
      (fun r hr => word_range hW' r (List.mem_append_left _ (hX.sublist.subset hr)))
  have hCutK : wordMass BK Q I = 0 := (hMass hIT).trans hCut
  have hRegK (X : List ℕ) (hX : X <:+: T) (h2 : 2 ≤ X.length) (hlt : X.length < T.length)
      (hNe : X ≠ I) : wordMass BK Q X ≠ 0 := by
    rw [hMass hX]
    exact hReg X (by simpa only [← List.append_assoc, List.dropLast_concat] using hX) h2 (by omega) hNe
  have hGen : genericPions n (pre ++ I ++ (post ++ [root])) = wordNumer BF (q n) T := by
    simp only [genericPions, CayleyTrees.amplitude, ← List.map_dropLast, wordNumer, BF]
    rw [← List.append_assoc, List.dropLast_concat]
  have hLeft : wordNumer BK Q I = CayleyTrees.amplitude (Matrix.toBilin' G) (I.map k ++ [-(I.map k).sum]) := by
    have hf (r : ℕ) (hr : r ∈ I) : pointSlots n k *ᵥ Q r = k r :=
      Contact.chartLeg_realize hn k hCons r (hIrange r hr).1 (hIrange r hr).2
    have hs : (I.map Q ++ [-(I.map Q).sum]).map (fun x => pointSlots n k *ᵥ x) =
        I.map k ++ [-(I.map k).sum] := by
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Matrix.mulVec_neg]
      rw [show pointSlots n k *ᵥ (I.map Q).sum = (I.map k).sum from pointSlots_mom hn k hCons I hIrange]
      congr 1
      exact List.map_congr_left hf
    simpa only [wordNumer, BK, H, ev, CayleyTrees.amplitude, List.dropLast_concat] using
      cayley_transport hn G k hG hNull hCons _ _ hs
  rw [hGen, ← hLeft]
  change RegularAt ev (wordMass BF (q n) I * wordNumer BF (q n) T) _
  by_cases hOdd : I.length % 2 = 1
  · cases I with
    | nil => simp at hI
    | cons a b =>
      have hDen : wordMass BF (q n) (a :: b) ≠ 0 :=
        channel_ne_zero n (a :: b) (hIT.sublist.nodup hT) hIrange hI hIN
      have hh := local_cut (head := a) (tail := b) (node := 0) ev BF BK (q n) Q hPair hRegK
        hT h0 hIT hOdd hI hDen hCutK
      let V := pre ++ [0] ++ post
      rw [show contract a b 0 T = V from contract_sandwich hT] at hh
      let qC := cutMom Q (a :: b) 0
      have hr (r : ℕ) (hr : r ∈ pre ++ post ++ [root]) :
          pointSlots n k *ᵥ qC r = k r := by
        have hr' : r ∈ T ++ [root] := by simp only [T, List.mem_append, List.mem_singleton] at hr ⊢; tauto
        have hu := word_range hW' r hr'
        have hne : r ≠ 0 := by omega
        rw [show qC r = Q r by simp only [qC, cutMom, Function.update_of_ne hne]]
        exact Contact.chartLeg_realize hn k hCons r hu.1 hu.2
      have h0' : pointSlots n k *ᵥ qC 0 = ((a :: b).map k).sum := by
        rw [show qC 0 = mom Q (a :: b) by simp only [qC, cutMom, Function.update_self]]
        exact pointSlots_mom hn k hCons (a :: b) hIrange
      have hs : ((V ++ [root]).map qC).map (fun x => pointSlots n k *ᵥ x) =
          pre.map k ++ [((a :: b).map k).sum] ++ (post ++ [root]).map k := by
        simp only [V, List.map_map, List.map_append, List.map_cons, List.map_nil, Function.comp_def, h0']
        have hpre : (pre.map (fun r => pointSlots n k *ᵥ qC r)) = pre.map k :=
          List.map_congr_left (fun r h => hr r (by simp [h]))
        have hpost : (post.map (fun r => pointSlots n k *ᵥ qC r)) = post.map k :=
          List.map_congr_left (fun r h => hr r (by simp [h]))
        simp only [hpre, hpost, hr root (by simp), List.append_assoc]
      have hRight : wordNumer BK qC V = CayleyTrees.amplitude (Matrix.toBilin' G)
          (pre.map k ++ [((a :: b).map k).sum] ++ (post ++ [root]).map k) := by
        simpa only [wordNumer, BK, H, ev, CayleyTrees.amplitude, ← List.map_dropLast, List.dropLast_concat] using
          cayley_transport hn G k hG hNull hCons _ _ hs
      change RegularAt ev (wordMass BF (q n) (a :: b) * wordNumer BF (q n) T)
        (-wordNumer BK Q (a :: b) * wordNumer BK qC V) at hh
      rw [hRight] at hh
      simpa only [neg_mul] using hh
  · have hN := cayleyNumer_regular ev BF BK (q n) Q hPair T (by
      intro X hX h3 h2 ho
      exact hRegK X hX (by omega) (by omega) (fun h => hOdd (h ▸ ho)))
    have hZero : RegularAt ev (wordMass BF (q n) I) 0 := hCutK ▸ wordMass_regular ev BF BK (q n) Q hPair I
    have hL0 : wordNumer BK Q I = 0 := CayleyTrees.numer_of_even _ (by simp only [List.length_map]; omega)
    rw [hL0, zero_mul, neg_zero]
    simpa only [wordNumer, zero_mul] using hZero.mul hN

end
end PionProjection.Residues
