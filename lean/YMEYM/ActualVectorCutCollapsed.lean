/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-vector-cut-collapsed-20261002/ActualVectorCutCollapsed.lean`.
Original SHA-256 `83db26e2a5c43da25649e7a1d3d4a694ef23e27bc145ee9ae49b4279aa460042`. -/
import YMEYM.ActualVectorCutCollapsedWords

/-!
# Actual scaled-current / numerator contraction at one proper cut

Only explicit squared momenta of the literal proper infixes are assumed
nonzero. The selected cut is excluded, and the complete amputated root
is never required to have nonzero mass. All data may have nonconstant
regular lifts in a LocalSpec.
-/

set_option autoImplicit false

namespace YMEYM.ActualVectorCutCollapsed

open Matrix TensorGenerators275 TensorSpecialization281 LocalSpec
  ActualVectorCutLocal ActualVectorCutSewing ActualVectorCutCollapsedWords

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

def CutReg (G : Matrix σ σ K) (p : Nat → σ → K) (I T : List Nat) : Prop :=
  ∀ u : List Nat, u <:+: T → 2 ≤ u.length → u.length < T.length → u ≠ I →
    dot G (mom p u) (mom p u) ≠ 0

def cutMom (p : Nat → σ → K) (I : List Nat) (node : Nat) : Nat → σ → K :=
  Function.update p node (mom p I)

def cutPol (G : Matrix σ σ K) (p e : Nat → σ → K) (I : List Nat)
    (node : Nat) : Nat → σ → K :=
  Function.update e node (numer G p e I)

theorem CutReg.infix {G : Matrix σ σ K} {p : Nat → σ → K} {I T U : List Nat}
    (h : CutReg G p I T) (hu : U <:+: T) : CutReg G p I U := by
  intro v hv h2 hlt hne
  exact h v (hv.trans hu) h2 (lt_of_lt_of_le hlt hu.length_le) hne

theorem CutReg.numerReg_cut {G : Matrix σ σ K} {p : Nat → σ → K} {I T : List Nat}
    (h : CutReg G p I T) (hi : I <:+: T) : NumerReg G p I := by
  intro u hu h2 hlt
  apply h u (hu.trans hi) h2 (lt_of_lt_of_le hlt hi.length_le)
  intro heq
  subst u
  omega

theorem CutReg.flatReg_uncut {G : Matrix σ σ K} {p : Nat → σ → K} {I T U : List Nat}
    (h : CutReg G p I T) (hu : U <:+: T) (hlt : U.length < T.length)
    (hn : ¬ I <:+: U) : FlatReg G p U := by
  intro v hv h2
  apply h v (hv.trans hu) h2 (lt_of_le_of_lt hv.length_le hlt)
  intro heq
  subst v
  exact hn hv

theorem CutReg.mass_superword {G : Matrix σ σ K} {p : Nat → σ → K} {I T U : List Nat}
    (h : CutReg G p I T) (hu : U <:+: T) (hlt : U.length < T.length)
    (hi : I <:+: U) (hI : 2 ≤ I.length) (hne : U ≠ I) :
    dot G (mom p U) (mom p U) ≠ 0 :=
  h U hu (le_trans hI hi.length_le) hlt hne

omit [Fintype σ] in
theorem mom_expand_update (p : Nat → σ → K) (I : List Nat) (node : Nat) (w : List Nat) :
    mom (cutMom p I node) w = mom p (expand I node w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show a :: w = [a] ++ w from rfl, expand_append]
    simp only [mom_append]
    rw [ih]
    by_cases ha : a = node
    · subst a
      simp [cutMom, mom_singleton, expand_singleton_node]
    · have hn : node ∉ [a] := by simpa [eq_comm] using ha
      rw [expand_eq_of_node_notMem I hn]
      simp [cutMom, mom_singleton, Function.update_of_ne ha]

omit [Fintype σ] in
theorem mom_contract (p : Nat → σ → K) {head node : Nat} {tail w : List Nat}
    (hex : expand (head :: tail) node (contract head tail node w) = w) :
    mom (cutMom p (head :: tail) node) (contract head tail node w) = mom p w := by
  rw [mom_expand_update, hex]

theorem current_cut_data_congr (G : Matrix σ σ K) (p e : Nat → σ → K)
    (I : List Nat) {node : Nat} {w : List Nat} (hn : node ∉ w) :
    current G (cutMom p I node) (cutPol G p e I node) w = current G p e w := by
  apply current_congr_on_word
  all_goals
    intro a ha
    have han : a ≠ node := by intro heq; subst a; exact hn ha
    exact Function.update_of_ne han _ _

/-- All genuinely evaluated denominators of the collapsed numerator
are nonzero. The selected block has become a singleton and is therefore
never evaluated with an inverse. -/
theorem CutReg.numerReg_contracted {G : Matrix σ σ K} {p : Nat → σ → K}
    {head node : Nat} {tail T : List Nat} (hr : CutReg G p (head :: tail) T)
    (hd : T.Nodup) (hn : node ∉ T) (hi : head :: tail <:+: T) :
    NumerReg G (cutMom p (head :: tail) node) (contract head tail node T) := by
  intro v hv h2 hlt
  have hex := (contract_of_infix hd hn hi).1
  have hiv := expand_infix (head :: tail) node hv
  rw [hex] at hiv
  have h2v : 2 ≤ (expand (head :: tail) node v).length :=
    le_trans h2 (expand_length_ge (head :: tail) node (by simp) v)
  have hltv := expand_length_lt (head :: tail) node (by simp) hv hlt
  rw [hex] at hltv
  have hh : head ∉ tail := (List.nodup_cons.mp (hi.nodup hd)).1
  have hcv := contract_expand hh
    (fun a ha => alphabet_contract head node tail T a (hv.sublist.subset ha))
  have hne : expand (head :: tail) node v ≠ head :: tail := by
    intro heq
    rw [heq, contract_cut head node tail hh] at hcv
    rw [← hcv] at h2
    simp at h2
  rw [mom_expand_update]
  exact hr _ hiv h2v hltv hne

theorem current_contract_outside (G : Matrix σ σ K) (p e : Nat → σ → K)
    (head node : Nat) (tail : List Nat) {w : List Nat}
    (hout : ∀ a ∈ w, a ∉ head :: tail) (hn : node ∉ w) :
    current G (cutMom p (head :: tail) node) (cutPol G p e (head :: tail) node)
      (contract head tail node w) = current G p e w := by
  rw [contract_eq_of_outside head node tail hout]
  exact current_cut_data_congr G p e _ hn

theorem not_cut_infix_of_outside {head : Nat} {tail w : List Nat}
    (hout : ∀ a ∈ w, a ∉ head :: tail) : ¬ head :: tail <:+: w := by
  intro hi
  exact hout head (hi.sublist.subset (by simp)) (by simp)

theorem numer_finset_eq (G : Matrix σ σ K) (p e : Nat → σ → K) (w : List Nat) :
    numer G p e w =
      (∑ xy ∈ (splits2 w).toFinset,
        bin G (current G p e xy.1) (current G p e xy.2) (mom p xy.1) (mom p xy.2)) +
      (∑ xyz ∈ (splits3 w).toFinset,
        tri G (current G p e xyz.1) (current G p e xyz.2.1) (current G p e xyz.2.2)) := by
  classical
  rw [numer_eq, ← List.sum_toFinset _ (splits2_nodup w),
    ← List.sum_toFinset _ (splits3_nodup w)]

variable {A F : Type*} [CommRing A] [Field F]
  {S : LocalSpec A F K} {GF : Matrix σ σ F} {GK : Matrix σ σ K}
  {pF eF : Nat → σ → F} {pK eK : Nat → σ → K}

/-- Binary induction step. The scaled-child input is the smaller-word
IH, subsequently discharged by the actual strong induction. -/
theorem binary_partition_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail T : List Nat}
    (hd : T.Nodup) (hn : node ∉ T) (hr : CutReg GK pK (head :: tail) T)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hcur : ∀ u : List Nat, u <:+: T → u.length < T.length → head :: tail <:+: u →
      S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • current GF pF eF u)
        (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
          (contract head tail node u)))
    {xy : List Nat × List Nat} (hs : xy ∈ splits2 T) :
    S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) •
      bin GF (current GF pF eF xy.1) (current GF pF eF xy.2) (mom pF xy.1) (mom pF xy.2))
      (if Good2 (head :: tail) xy then
        bin GK
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
            (contract head tail node xy.1))
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
            (contract head tail node xy.2))
          (mom (cutMom pK (head :: tail) node) (contract head tail node xy.1))
          (mom (cutMom pK (head :: tail) node) (contract head tail node xy.2)) else 0) := by
  classical
  obtain ⟨ix,iy⟩ := infix_of_mem_splits2 hs
  obtain ⟨lx,ly⟩ := length_lt_of_mem_splits2 hs
  obtain ⟨hcat,hx,hy⟩ := mem_splits2.mp hs
  have hdxy : (xy.1 ++ xy.2).Nodup := by rwa [hcat]
  have hnxy : node ∉ xy.1 ++ xy.2 := by rwa [hcat]
  have hdis := (List.nodup_append'.mp hdxy).2.2
  have hnx : node ∉ xy.1 := fun h => hn (ix.sublist.subset h)
  have hny : node ∉ xy.2 := fun h => hn (iy.sublist.subset h)
  by_cases hg : Good2 (head :: tail) xy
  · rw [ite_eq_left hg]
    obtain ⟨hex,hey,_,_⟩ := good2_contract_parts hdxy hnxy hx hy hg
    rw [mom_contract pK hex, mom_contract pK hey]
    rcases hg with hix | hiy
    · have hout := outside_of_disjoint_cut hdis hix
      have hfy := hr.flatReg_uncut iy ly (not_cut_infix_of_outside hout)
      have hry := current_rel hG hp he hfy
      rw [← current_contract_outside GK pK eK head node tail hout hny] at hry
      have hv := relV_bin hG (hcur xy.1 ix lx hix) hry (relV_mom hp xy.1) (relV_mom hp xy.2)
      rw [bin_smul_left] at hv
      exact hv
    · have hout := outside_of_disjoint_cut hdis.symm hiy
      have hfx := hr.flatReg_uncut ix lx (not_cut_infix_of_outside hout)
      have hrx := current_rel hG hp he hfx
      rw [← current_contract_outside GK pK eK head node tail hout hnx] at hrx
      have hv := relV_bin hG hrx (hcur xy.2 iy ly hiy) (relV_mom hp xy.1) (relV_mom hp xy.2)
      rw [bin_smul_right] at hv
      exact hv
  · rw [ite_eq_right hg]
    have hix : ¬ head :: tail <:+: xy.1 := fun h => hg (Or.inl h)
    have hiy : ¬ head :: tail <:+: xy.2 := fun h => hg (Or.inr h)
    have hv := relV_bin hG (current_rel hG hp he (hr.flatReg_uncut ix lx hix))
      (current_rel hG hp he (hr.flatReg_uncut iy ly hiy)) (relV_mom hp xy.1) (relV_mom hp xy.2)
    have hD : S.Rel (dot GF (mom pF (head :: tail)) (mom pF (head :: tail))) 0 := by
      simpa only [hcut] using rel_dot hG (relV_mom hp (head :: tail)) (relV_mom hp (head :: tail))
    simpa only [zero_smul] using RelV.smul hD hv

/-- All three slots of the actual ternary vertex, including partitions
that cut through I and therefore have zero scaled endpoint. -/
theorem ternary_partition_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail T : List Nat}
    (hd : T.Nodup) (hn : node ∉ T) (hr : CutReg GK pK (head :: tail) T)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hcur : ∀ u : List Nat, u <:+: T → u.length < T.length → head :: tail <:+: u →
      S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • current GF pF eF u)
        (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
          (contract head tail node u)))
    {xyz : List Nat × List Nat × List Nat} (hs : xyz ∈ splits3 T) :
    S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) •
      tri GF (current GF pF eF xyz.1) (current GF pF eF xyz.2.1) (current GF pF eF xyz.2.2))
      (if Good3 (head :: tail) xyz then
        tri GK
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
            (contract head tail node xyz.1))
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
            (contract head tail node xyz.2.1))
          (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
            (contract head tail node xyz.2.2)) else 0) := by
  classical
  obtain ⟨ix,iy,iz⟩ := infix_of_mem_splits3 hs
  obtain ⟨lx,ly,lz⟩ := length_lt_of_mem_splits3 hs
  obtain ⟨hcat,_,_,_⟩ := mem_splits3.mp hs
  have hdxyz : (xyz.1 ++ xyz.2.1 ++ xyz.2.2).Nodup := by rwa [hcat]
  have hdisxy := (List.nodup_append'.mp (List.nodup_append'.mp hdxyz).1).2.2
  have hdisxyz := (List.nodup_append'.mp hdxyz).2.2
  have hdisxz : List.Disjoint xyz.1 xyz.2.2 := List.disjoint_left.mpr fun a ha hz =>
    (List.disjoint_left.mp hdisxyz) (by simp [ha]) hz
  have hdisyz : List.Disjoint xyz.2.1 xyz.2.2 := List.disjoint_left.mpr fun a ha hz =>
    (List.disjoint_left.mp hdisxyz) (by simp [ha]) hz
  have hregular : ∀ u : List Nat, u <:+: T → u.length < T.length →
      (∀ a ∈ u, a ∉ head :: tail) →
      S.RelV (current GF pF eF u)
        (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
          (contract head tail node u)) := by
    intro u hu hlt hout
    have hru := current_rel hG hp he (hr.flatReg_uncut hu hlt (not_cut_infix_of_outside hout))
    have hnu : node ∉ u := fun h => hn (hu.sublist.subset h)
    rw [← current_contract_outside GK pK eK head node tail hout hnu] at hru
    exact hru
  by_cases hg : Good3 (head :: tail) xyz
  · rw [ite_eq_left hg]
    rcases hg with hix | hiy | hiz
    · have hv := relV_tri hG (hcur xyz.1 ix lx hix)
        (hregular xyz.2.1 iy ly (outside_of_disjoint_cut hdisxy hix))
        (hregular xyz.2.2 iz lz (outside_of_disjoint_cut hdisxz hix))
      rw [tri_smul_left] at hv
      exact hv
    · have hv := relV_tri hG
        (hregular xyz.1 ix lx (outside_of_disjoint_cut hdisxy.symm hiy))
        (hcur xyz.2.1 iy ly hiy)
        (hregular xyz.2.2 iz lz (outside_of_disjoint_cut hdisyz hiy))
      rw [tri_smul_middle] at hv
      exact hv
    · have hv := relV_tri hG
        (hregular xyz.1 ix lx (outside_of_disjoint_cut hdisxz.symm hiz))
        (hregular xyz.2.1 iy ly (outside_of_disjoint_cut hdisyz.symm hiz))
        (hcur xyz.2.2 iz lz hiz)
      rw [tri_smul_right] at hv
      exact hv
  · rw [ite_eq_right hg]
    have hix : ¬ head :: tail <:+: xyz.1 := fun h => hg (Or.inl h)
    have hiy : ¬ head :: tail <:+: xyz.2.1 := fun h => hg (Or.inr (Or.inl h))
    have hiz : ¬ head :: tail <:+: xyz.2.2 := fun h => hg (Or.inr (Or.inr h))
    have hv := relV_tri hG (current_rel hG hp he (hr.flatReg_uncut ix lx hix))
      (current_rel hG hp he (hr.flatReg_uncut iy ly hiy))
      (current_rel hG hp he (hr.flatReg_uncut iz lz hiz))
    have hD : S.Rel (dot GF (mom pF (head :: tail)) (mom pF (head :: tail))) 0 := by
      simpa only [hcut] using rel_dot hG (relV_mom hp (head :: tail)) (relV_mom hp (head :: tail))
    simpa only [zero_smul] using RelV.smul hD hv

/-- The actual numerator recursion step. Its only dynamical input is the
scaled-current induction hypothesis for strictly shorter children. -/
theorem numer_cut_step
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail T : List Nat}
    (hd : T.Nodup) (hn : node ∉ T) (hi : head :: tail <:+: T)
    (hr : CutReg GK pK (head :: tail) T)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hcur : ∀ u : List Nat, u <:+: T → u.length < T.length → head :: tail <:+: u →
      S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • current GF pF eF u)
        (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
          (contract head tail node u))) :
    S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • numer GF pF eF T)
      (numer GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (contract head tail node T)) := by
  classical
  let pc := cutMom pK (head :: tail) node
  let ec := cutPol GK pK eK (head :: tail) node
  let f2 := fun (xy : List Nat × List Nat) =>
    bin GK (current GK pc ec xy.1) (current GK pc ec xy.2) (mom pc xy.1) (mom pc xy.2)
  let f3 := fun (xyz : List Nat × List Nat × List Nat) =>
    tri GK (current GK pc ec xyz.1) (current GK pc ec xyz.2.1) (current GK pc ec xyz.2.2)
  have h2 := RelV.finset_sum (splits2 T).toFinset
    (fun xy hxy => binary_partition_cut hG hp he hd hn hr hcut hcur (List.mem_toFinset.mp hxy))
  have h3 := RelV.finset_sum (splits3 T).toFinset
    (fun xyz hxyz => ternary_partition_cut hG hp he hd hn hr hcut hcur (List.mem_toFinset.mp hxyz))
  change S.RelV
    (∑ xy ∈ (splits2 T).toFinset,
      dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) •
        bin GF (current GF pF eF xy.1) (current GF pF eF xy.2) (mom pF xy.1) (mom pF xy.2))
    (∑ xy ∈ (splits2 T).toFinset,
      if Good2 (head :: tail) xy then
        f2 (contract head tail node xy.1,contract head tail node xy.2) else 0) at h2
  change S.RelV
    (∑ xyz ∈ (splits3 T).toFinset,
      dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) •
        tri GF (current GF pF eF xyz.1) (current GF pF eF xyz.2.1) (current GF pF eF xyz.2.2))
    (∑ xyz ∈ (splits3 T).toFinset,
      if Good3 (head :: tail) xyz then
        f3 (contract head tail node xyz.1,contract head tail node xyz.2.1,
          contract head tail node xyz.2.2) else 0) at h3
  rw [← Finset.smul_sum, ← Finset.sum_filter, sum_good2_contract hd hn hi f2] at h2
  rw [← Finset.smul_sum, ← Finset.sum_filter, sum_good3_contract hd hn hi f3] at h3
  have hsum := h2.add h3
  rw [← smul_add, ← numer_finset_eq GF pF eF T] at hsum
  change S.RelV _
    ((∑ xy ∈ (splits2 (contract head tail node T)).toFinset,
      bin GK (current GK pc ec xy.1) (current GK pc ec xy.2) (mom pc xy.1) (mom pc xy.2)) +
     (∑ xyz ∈ (splits3 (contract head tail node T)).toFinset,
      tri GK (current GK pc ec xyz.1) (current GK pc ec xyz.2.1) (current GK pc ec xyz.2.2))) at hsum
  rw [← numer_finset_eq] at hsum
  exact hsum

/-- Convert a scaled numerator to a scaled current only when this
superword's endpoint mass is explicitly nonzero. -/
theorem scaled_current_of_scaled_numer
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    {head node : Nat} {tail U : List Nat}
    (hd : U.Nodup) (hn : node ∉ U) (hi : head :: tail <:+: U)
    (hI : 2 ≤ (head :: tail).length) (hne : U ≠ head :: tail)
    (hMass : dot GK (mom pK U) (mom pK U) ≠ 0)
    (hNum : S.RelV
      (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • numer GF pF eF U)
      (numer GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (contract head tail node U))) :
    S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • current GF pF eF U)
      (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (contract head tail node U)) := by
  have h2 : 2 ≤ U.length := le_trans hI hi.length_le
  have hlt : (head :: tail).length < U.length := by
    apply lt_of_le_of_ne hi.length_le
    intro heq
    exact hne (hi.eq_of_length heq).symm
  have hclen := contract_length_of_infix (node := node) hd hi
  have hc2 : 2 ≤ (contract head tail node U).length := by omega
  have hex := (contract_of_infix hd hn hi).1
  rw [current_of_two_le GF pF eF h2, current_of_two_le GK _ _ hc2, mom_contract pK hex]
  have hv := RelV.smul ((rel_dot hG (relV_mom hp U) (relV_mom hp U)).inv hMass) hNum
  rw [smul_comm] at hv
  exact hv

/-- Every word length: the scaled *actual* numerator is the actual
numerator after replacing the selected interval by one node. The node
polarization is the actual lower numerator. No residue/IH hypothesis is
present in this theorem, and the complete amputated root may be null. -/
theorem numer_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail T : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hd : T.Nodup) (hn : node ∉ T) (hi : head :: tail <:+: T)
    (hr : CutReg GK pK (head :: tail) T) :
    S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • numer GF pF eF T)
      (numer GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (contract head tail node T)) := by
  have hmain : ∀ n : Nat, ∀ U : List Nat, U.length = n → U.Nodup → node ∉ U →
      head :: tail <:+: U → CutReg GK pK (head :: tail) U →
      S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • numer GF pF eF U)
        (numer GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
          (contract head tail node U)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hlen hdu hnu hiu hru
      apply numer_cut_step hG hp he hdu hnu hiu hru hcut
      intro V hv hlt hiv
      have hdv : V.Nodup := hv.nodup hdu
      have hnv : node ∉ V := fun h => hnu (hv.sublist.subset h)
      by_cases heq : V = head :: tail
      · subst V
        have hroot := root_current_cut hG hp he hI (hru.numerReg_cut hiu) hden
        have hc := contract_cut head node tail (List.nodup_cons.mp hdv).1
        simpa only [hc, current_singleton, cutPol, Function.update_self] using hroot
      · have hNum := ih V.length (by omega) V rfl hdv hnv hiv (hru.infix hv)
        exact scaled_current_of_scaled_numer hG hp hdv hnv hiv hI heq
          (hru.mass_superword hv hlt hiv hI heq) hNum
  exact hmain T.length T rfl hd hn hi hr

/-- Ordinary proper children not containing the selected cut are
regular, and multiplying them by the cut denominator gives zero. -/
theorem current_uncut_infix
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {I T U : List Nat}
    (hr : CutReg GK pK I T) (hu : U <:+: T) (hlt : U.length < T.length)
    (hi : ¬ I <:+: U) (hcut : dot GK (mom pK I) (mom pK I) = 0) :
    S.RelV (current GF pF eF U) (current GK pK eK U) ∧
    S.RelV (dot GF (mom pF I) (mom pF I) • current GF pF eF U) 0 := by
  have hJ := current_rel hG hp he (hr.flatReg_uncut hu hlt hi)
  have hD : S.Rel (dot GF (mom pF I) (mom pF I)) 0 := by
    simpa only [hcut] using rel_dot hG (relV_mom hp I) (relV_mom hp I)
  exact ⟨hJ,by simpa only [zero_smul] using RelV.smul hD hJ⟩

/-- Every proper marked child: the root-cut case and all strict
superwords are both proved from the actual recursion. -/
theorem current_cut_infix
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node : Nat} {tail T U : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hd : T.Nodup) (hn : node ∉ T) (hi : head :: tail <:+: T)
    (hr : CutReg GK pK (head :: tail) T)
    (hu : U <:+: T) (hlt : U.length < T.length) (hiu : head :: tail <:+: U) :
    S.RelV (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) • current GF pF eF U)
      (current GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (contract head tail node U)) := by
  have hdu := hu.nodup hd
  have hnu : node ∉ U := fun h => hn (hu.sublist.subset h)
  by_cases heq : U = head :: tail
  · subst U
    have hroot := root_current_cut hG hp he hI (hr.numerReg_cut hi) hden
    have hc := contract_cut head node tail (List.nodup_cons.mp hdu).1
    simpa only [hc, current_singleton, cutPol, Function.update_self] using hroot
  · exact scaled_current_of_scaled_numer hG hp hdu hnu hiu hI heq
      (hr.mass_superword hu hlt hiu hI heq)
      (numer_cut hG hp he hI hden hcut hdu hnu hiu (hr.infix hu))

/-- A proper original cut leaves at least two letters in the collapsed
amputated root, hence at least three external legs on that lower side. -/
theorem collapsed_root_length {head node : Nat} {tail T : List Nat}
    (hd : T.Nodup) (hi : head :: tail <:+: T)
    (hlt : (head :: tail).length < T.length) :
    2 ≤ (contract head tail node T).length := by
  have hlen := contract_length_of_infix (node := node) hd hi
  omega

/-- The actual YM amplitude at every proper interval cut is the
actual collapsed lower amplitude with node polarization Num(I).
This is a cleared-denominator statement, not evaluation of a singular
current using a totalized inverse. No root-mass assumption is used. -/
theorem ym_amp_cut
    (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {head node k : Nat} {tail T : List Nat}
    (hI : 2 ≤ (head :: tail).length)
    (hden : dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) ≠ 0)
    (hcut : dot GK (mom pK (head :: tail)) (mom pK (head :: tail)) = 0)
    (hd : T.Nodup) (hn : node ∉ T) (hk : k ≠ node)
    (hi : head :: tail <:+: T) (hr : CutReg GK pK (head :: tail) T) :
    S.Rel (dot GF (mom pF (head :: tail)) (mom pF (head :: tail)) *
      ymAmp GF pF eF (T ++ [k]))
      (ymAmp GK (cutMom pK (head :: tail) node) (cutPol GK pK eK (head :: tail) node)
        (contract head tail node T ++ [k])) := by
  have hN := numer_cut hG hp he hI hden hcut hd hn hi hr
  have hv := rel_dot hG hN (he k)
  simp only [ymAmp, List.dropLast_concat, List.getLastD_concat, cutPol,
    Function.update_of_ne hk, dot_smul_left] at hv ⊢
  exact hv

end
end YMEYM.ActualVectorCutCollapsed
