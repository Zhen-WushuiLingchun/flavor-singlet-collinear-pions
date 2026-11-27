import YMEYM.Round8AssemblyRelabel
import YMEYM.Round8CutChart

/-! The two lower-point regular words on an actual rational cut. -/
set_option autoImplicit false

namespace PionProjection.Contact

open YMEYM TensorGenerators275 ActualVectorCutCollapsed ActualVectorCutCollapsedWords

section

variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

omit [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] in
private theorem update_map_of_not_mem (k : ℕ → σ → K) (v : σ → K)
    {w : List ℕ} (h : 0 ∉ w) : w.map (Function.update k 0 v) = w.map k := by
  apply List.map_congr_left
  intro a ha
  have hne : a ≠ 0 := fun he => h (he ▸ ha)
  exact Function.update_of_ne hne v k

/-- The cut hypotheses put both lower words in the regular domain needed
for specialization. The two internal outgoing momenta have opposite signs. -/
theorem lower_cut_identities (G : Matrix σ σ K) (k : ℕ → σ → K)
    (n i j : ℕ) (pre I post : List ℕ) (hc : Residues.CutPoint n G k pre I post)
    (hi : i ∈ I) (hj : j ∈ pre ++ post) (he : n % 2 = 0)
    (hlodd : I.length % 2 = 1)
    (ih : ∀ m < n, 4 ≤ m → m % 2 = 0 → GenericProjectionAt m) :
    projectedTree G (Function.update k 0 (-mom k I)) i 0 (I ++ [0]) =
      (-1 : K) ^ ((I.length + 1) / 2) *
        CayleyTrees.amplitude (Matrix.toBilin' G) (I.map k ++ [-(I.map k).sum]) ∧
    projectedTree G (Function.update k 0 (mom k I)) 0 j (pre ++ [0] ++ post) =
      (-1 : K) ^ ((n + 1 - I.length) / 2) *
        CayleyTrees.amplitude (Matrix.toBilin' G) (pre.map k ++ [(I.map k).sum] ++ post.map k) := by
  obtain ⟨hperm, hpost, hImin, hImax, hg, hnull, hcons, hcut, hreg⟩ := hc
  have hupperlen := Residues.word_length hperm
  have huppernd := Residues.word_nodup hperm
  have hpositive (a : ℕ) (ha : a ∈ pre ++ I ++ post) : a ≠ 0 := by
    have hh := (Residues.word_range hperm a ha).1
    omega
  have hI0 : 0 ∉ I := fun hm => hpositive 0 (by simp [hm]) rfl
  have hpre0 : 0 ∉ pre := fun hm => hpositive 0 (by simp [hm]) rfl
  have hpost0 : 0 ∉ post := fun hm => hpositive 0 (by simp [hm]) rfl
  have hunull (a : ℕ) (ha : a ∈ pre ++ I ++ post) : dot G (k a) (k a) = 0 :=
    hnull a (Residues.word_range hperm a ha).1 (Residues.word_range hperm a ha).2
  let L := I ++ [0]
  let R := pre ++ [0] ++ post
  let kL := Function.update k 0 (-mom k I)
  let kR := Function.update k 0 (mom k I)
  have hLlen : L.length = I.length + 1 := by simp [L]
  have hRlen : R.length = n + 1 - I.length := by
    simp only [R, List.length_append, List.length_singleton]
    simp only [List.length_append] at hupperlen
    omega
  have hLmin : 4 ≤ L.length := by omega
  have hRmin : 4 ≤ R.length := by omega
  have hLeven : L.length % 2 = 0 := by omega
  have hReven : R.length % 2 = 0 := by omega
  have hIin : I <:+: pre ++ I ++ post := ⟨pre, post, rfl⟩
  have hInd := hIin.nodup huppernd
  have hLnd : L.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨hInd, by simp, List.disjoint_left.mpr ?_⟩
    intro a ha hs
    have h : a = 0 := List.mem_singleton.mp hs
    exact hI0 (h ▸ ha)
  have hrestSub : List.Sublist (pre ++ post) (pre ++ I ++ post) := by
    rw [List.append_assoc]
    exact (List.sublist_append_right I post).append_left pre
  have hRnd : R.Nodup := by
    have hpermR : R.Perm (0 :: (pre ++ post)) := by
      rw [show R = pre ++ 0 :: post by simp [R, List.append_assoc]]
      exact List.perm_middle
    exact hpermR.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [hpre0, hpost0],
      hrestSub.nodup huppernd⟩)
  have hLmap : L.map kL = I.map k ++ [-mom k I] := by
    simp only [L, kL, List.map_append, List.map_cons, List.map_nil, Function.update_self]
    rw [update_map_of_not_mem k _ hI0]
  have hRmap : R.map kR = pre.map k ++ [mom k I] ++ post.map k := by
    simp only [R, kR, List.map_append, List.map_cons, List.map_nil, Function.update_self]
    rw [update_map_of_not_mem k _ hpre0, update_map_of_not_mem k _ hpost0]
  have hLnull (a : ℕ) (ha : a ∈ L) : dot G (kL a) (kL a) = 0 := by
    by_cases ha0 : a = 0
    · subst a
      simp only [kL, Function.update_self, dot_neg_left, dot_neg_right, neg_neg, hcut]
    have hap : a ∈ I := by simpa [L, ha0] using ha
    simpa only [kL, Function.update_of_ne ha0] using hunull a (by simp [hap])
  have hRnull (a : ℕ) (ha : a ∈ R) : dot G (kR a) (kR a) = 0 := by
    by_cases ha0 : a = 0
    · subst a
      simpa only [kR, Function.update_self] using hcut
    have hap : a ∈ pre ++ post := by
      simp only [R, List.mem_append, List.mem_singleton, ha0, or_false] at ha
      exact List.mem_append.mpr ha
    simpa only [kR, Function.update_of_ne ha0] using hunull a (hrestSub.subset hap)
  have hLcons : mom kL L = 0 := by
    unfold mom
    rw [hLmap, List.sum_append, List.sum_singleton]
    exact add_neg_cancel (mom k I)
  have hRcons : mom kR R = 0 := by
    unfold mom at hcons ⊢
    rw [hRmap, List.sum_append, List.sum_append, List.sum_singleton]
    change (pre.map k).sum + (I.map k).sum + (post.map k).sum = 0
    rw [← List.sum_append, ← List.sum_append, ← List.map_append, ← List.map_append]
    exact (hperm.map k).sum_eq.trans hcons
  let U := pre ++ I ++ post.dropLast
  have hU : (pre ++ I ++ post).dropLast = U := List.dropLast_append_of_ne_nil hpost
  have hUlen : U.length = n - 1 := by rw [← hU, List.length_dropLast, hupperlen]
  have hUsub : List.Sublist U (pre ++ I ++ post) := hU ▸ List.dropLast_sublist _
  have hUdp := hUsub.nodup huppernd
  have hUz : 0 ∉ U := fun h => hpositive 0 (hUsub.subset h) rfl
  have hIU : I <:+: U := ⟨pre, post.dropLast, rfl⟩
  have hcutReg : CutReg G k I U := by
    intro X hX h2 hlt hne
    exact hreg X (hU.symm ▸ hX) h2 (by omega) hne
  have hLreg (X : List ℕ) (hX : X <:+: L.dropLast) (h2 : 2 ≤ X.length)
      (hx : X.length + 2 ≤ L.length) : dot G (mom kL X) (mom kL X) ≠ 0 := by
    have hX' : X <:+: I := by simpa [L, List.dropLast_concat] using hX
    have hk : mom kL X = mom k X := by
      unfold mom
      exact congrArg List.sum (update_map_of_not_mem k _ (fun h => hI0 (hX'.subset h)))
    rw [hk]
    have hIlt : X.length < I.length := by omega
    exact hcutReg X (hX'.trans hIU) h2 (hIlt.trans_le hIU.length_le) (fun h => by subst X; omega)
  have hRreg (X : List ℕ) (hX : X <:+: R.dropLast) (h2 : 2 ≤ X.length)
      (hx : X.length + 2 ≤ R.length) : dot G (mom kR X) (mom kR X) ≠ 0 := by
    obtain ⟨a, tail, hI⟩ := List.exists_cons_of_ne_nil (show I ≠ [] by
      intro h; simp [h] at hImin)
    have hIRest := outside_of_nodup_sandwich (l := pre) (I := I) (r := post.dropLast) hUdp
    have hhead : a ∉ tail := (List.nodup_cons.mp (hI ▸ hInd)).1
    have hRdrop : R.dropLast = pre ++ [0] ++ post.dropLast :=
      List.dropLast_append_of_ne_nil hpost
    have hcontract : contract a tail 0 U = R.dropLast := by
      rw [hRdrop]
      change contract a tail 0 (pre ++ I ++ post.dropLast) = _
      rw [hI, contract_append, contract_append, contract_cut a 0 tail hhead,
        contract_eq_of_outside _ _ _ (hI ▸ hIRest.1),
        contract_eq_of_outside _ _ _ (hI ▸ hIRest.2)]
    have hreg' : CutReg G k (a :: tail) U := hI ▸ hcutReg
    have hI' : a :: tail <:+: U := hI ▸ hIU
    have hlow := hreg'.numerReg_contracted hUdp hUz hI'
    rw [hcontract] at hlow
    have hlen := List.length_dropLast (xs := R)
    have haz : X.length < R.dropLast.length := by omega
    simpa only [cutMom, ← hI, kR] using hlow X hX h2 haz
  have hyL := regular_of_generic G kL i 0 L (ih L.length (by omega) hLmin hLeven)
    hLmin hLnd (by simp [L, hi]) (by simp [L]) (hpositive i (by simp [hi])) hg hLnull hLcons hLreg
  have hyR := regular_of_generic G kR 0 j R (ih R.length (by omega) hRmin hReven)
    hRmin hRnd (by simp [R]) (by
      rcases List.mem_append.mp hj with h | h <;> simp [R, h])
    (Ne.symm (hpositive j (hrestSub.subset hj))) hg hRnull hRcons hRreg
  rw [hLlen, hLmap] at hyL
  rw [hRlen, hRmap] at hyR
  exact ⟨by simpa only [kL, L, mom] using hyL, by simpa only [kR, R, mom] using hyR⟩

end
end PionProjection.Contact
