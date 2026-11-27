import YMEYM.Round8AssemblyCut
import YMEYM.Round8AssemblyLinear
import YMEYM.Round8ResidueCancel
import YMEYM.Round8SeedContracts
import YMEYM.Round8LinearForm
import LocalDifference

/-! Appendix A.1: apply the lower tree identities to the residues, then use
polynomiality, homogeneity and the single-soft faces to close the induction. -/
set_option autoImplicit false

namespace PionProjection.Contact

noncomputable section

open YMEYM TensorGenerators275

universe u v

private theorem four_point_generic (trace : TracePair.TracePairIndependent) : GenericProjectionAt 4 := by
  intro i j hi hin hj hjn hij
  have hretag := trace 4 i j 1 3 (by decide) (by decide) hi hin hj hjn hij
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [diff, hretag]
  change projectedTree (gram 4) (q 4) 1 3 [1,2,3,4] -
    (-1 : Func 4)^2 * CayleyTrees.amplitude (Matrix.toBilin' (gram 4)) [q 4 1, q 4 2, q 4 3, q 4 4] = 0
  rw [Residues.fourPointContract (Func 4) (Axis 4) (gram 4) (q 4) 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), CayleyTrees.amp4]
  have hcons : q 4 1 + q 4 2 + q 4 3 + q 4 4 = 0 := by
    funext d
    fin_cases d <;> norm_num [q, Pi.add_apply]
  have hsum : q 4 1 + q 4 3 = -(q 4 2 + q 4 4) := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = q 4 1 + q 4 2 + q 4 3 + q 4 4 := by abel
      _ = 0 := hcons
  let ev := algebraMap (Base 4) (Func 4)
  have hsym : (gram 4).IsSymm := mappedGram_symm ev
  have hnull2 : dot (gram 4) (q 4 2) (q 4 2) = 0 := by
    rw [dot_eq_bilin]
    exact chartLeg_null ev (by decide) 2 (by decide) (by decide)
  have hnull4 : dot (gram 4) (q 4 4) (q 4 4) = 0 := by
    rw [dot_eq_bilin]
    exact chartLeg_null ev (by decide) 4 (by decide) (by decide)
  rw [hsum, ← dot_eq_bilin]
  simp only [dot_neg_left, dot_neg_right, neg_neg, dot_add_left, dot_add_right,
    hnull2, hnull4, dot_comm hsym (q 4 4) (q 4 2), zero_add, add_zero, neg_one_sq, one_mul]
  ring

private theorem generic_projection (trace : TracePair.TracePairIndependent)
    (face : SoftFaceContract) (n : ℕ) :
    4 ≤ n → n % 2 = 0 → GenericProjectionAt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn he
    by_cases hfour : n = 4
    · subst n
      exact four_point_generic trace
    have h6 : 6 ≤ n := by omega
    intro i j hi hin hj hjn hij
    let c := (blocks n).map (Residues.channelPoly n)
    have hpair : c.Pairwise IsRelPrime := by
      dsimp only [c]
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hI hJ hne => relPrime_block_polynomials hn hI hJ hne)
        (blocks_nodup n)
    have hlen : 1 ≤ c.length := by
      have hmem : List.range' 1 2 ∈ blocks n := block_shape.mpr
        ⟨0, 2, by omega, by omega, by omega, rfl⟩
      change 0 < ((blocks n).map (Residues.channelPoly n)).length
      rw [List.length_map]
      exact List.length_pos_of_mem hmem
    have hclear (k : ℕ) (hk : k < c.length) :
        ∃ A : Base n, algebraMap (Base n) (Func n) (c.eraseIdx k).prod * diff n i j =
          algebraMap (Base n) (Func n) A := by
      have hk' : k < (blocks n).length := by simpa [c] using hk
      let X := (blocks n)[k]'hk'
      obtain ⟨a, l, hl, hu, ha, hX⟩ := block_shape.mp (List.getElem_mem hk' : X ∈ blocks n)
      let I := List.range' (a + 1) l
      let pre := List.range' 1 a
      let post := List.range' (a + l + 1) (n - a - l)
      have hI : a + 1 ∈ I := List.mem_range'_1.mpr ⟨le_rfl, by omega⟩
      have hpost : n ∈ pre ++ post := List.mem_append.mpr
        (Or.inr (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
      have hword : pre ++ I ++ post = List.range' 1 n := standard_append_block n a l (by omega)
      have htrace : diff n (a + 1) n = diff n i j := by
        simp only [diff, trace n (a + 1) n i j hn he (by omega) (by omega)
          (by omega) le_rfl (by omega) hi hin hj hjn hij]
      have residue (σ : Type) [Fintype σ] [DecidableEq σ]
          (G : Matrix σ σ ℚ) (p : ℕ → σ → ℚ) (hcut : Residues.CutPoint n G p pre I post) :
          RegularAt (Residues.pointEval n G p) (chan n I * diff n i j) 0 := by
        have r := Residues.residueCancelContract ℚ σ G p n (a + 1) n pre I post
          hcut hI hpost he
          (fun odd => (lower_cut_identities G p n (a + 1) n pre I post hcut hI hpost he odd ih).1)
          (fun odd => (lower_cut_identities G p n (a + 1) n pre I post hcut hI hpost he odd ih).2)
        rw [hword] at r
        change RegularAt (Residues.pointEval n G p) (chan n I * diff n (a + 1) n) 0 at r
        rwa [htrace] at r
      obtain ⟨A, hA⟩ := residueDivisibility n i j a l hn hl hu ha residue
      have herase : (blocks n).eraseIdx k = (blocks n).erase I := by
        rw [show I = X from hX.symm, List.erase_eq_eraseIdx_of_idxOf]
        simp only [X, (blocks_nodup n).idxOf_getElem k hk']
      have hpol : (algebraMap (Base n) (Func n)) ∘ (Residues.channelPoly n) = chan n :=
        funext (fun X => Residues.channelPoly_generic n X)
      have hcleared : (((blocks n).erase I).map (chan n)).prod * diff n i j =
          algebraMap (Base n) (Func n) A := hA
      refine ⟨A, ?_⟩
      simpa only [c, List.eraseIdx_map, herase, map_list_prod, List.map_map, hpol] using hcleared
    obtain ⟨A, hA⟩ := HiddenZeros.local_difference (Base n) c (diff n i j) hpair hclear hlen
    have hdeg := linearForm n i j A hn hi hin hj hjn hij hA
    have hfaces (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
        (s : ℕ → ℕ → ℚ) (hsym : ∀ a b, s a b = s b a) (hdiag : ∀ a, s a a = 0)
        (hrow : ∀ a, 1 ≤ a → a ≤ n → ∑ b ∈ Finset.Icc 1 n, s a b = 0)
        (hzero : ∀ a, s ℓ a = 0) :
        MvPolynomial.eval (fun e : Edge n => s (e.val.1.val + 1) (e.val.2.val + 1)) A = 0 := by
      let a := if ℓ = 1 then 2 else 1
      let b := if ℓ = 3 then 4 else 3
      have ha : 1 ≤ a ∧ a ≤ n ∧ ℓ ≠ a := by
        dsimp [a]; split_ifs <;> omega
      have hb : 1 ≤ b ∧ b ≤ n ∧ ℓ ≠ b := by
        dsimp [b]; split_ifs <;> omega
      have hab : a ≠ b := by
        dsimp [a, b]; split_ifs <;> omega
      have hretag : diff n a b = diff n i j := by
        simp only [diff, trace n a b i j hn he ha.1 ha.2.1 hb.1 hb.2.1 hab hi hin hj hjn hij]
      exact face n a b ℓ A h6 he ha.1 ha.2.1 hb.1 hb.2.1 hab hℓ hℓn ha.2.2 hb.2.2
        (hretag.trans hA) s hsym hdiag hrow hzero
    rw [hA, linear_eq_zero_of_all_soft h6 A hdeg hfaces, map_zero]

theorem assembly_of_soft_face (face : SoftFaceContract) : AssemblyContract.{u, v} := by
  intro trace K _ _ σ _ _ g k i j W hn hnd hi hj hij he hnull hcons hreg
  refine regular_of_generic (Matrix.diagonal g) k i j W (generic_projection trace face W.length hn he)
    hn hnd hi hj hij (Matrix.isSymm_diagonal _) ?_ hcons ?_
  · simpa only [dot_eq_bilin] using hnull
  · intro X hX h2 hu
    rw [← Residues.prop_dot]
    have h' : X <:+: W.rotate 0 := by
      simpa using hX.trans (List.dropLast_prefix W).isInfix
    exact hreg 0 X h' h2 hu

end
end PionProjection.Contact
