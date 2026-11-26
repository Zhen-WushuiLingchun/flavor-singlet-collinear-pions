import YMEYM.DiskKernelInverse

/-! The actual recursive momentum kernel and leading BG inverse with an arbitrary
first-leg anchor. This is the proper-word identity; no full-label regularity is used. -/
set_option autoImplicit false
namespace YMEYM.KLTArbitraryAnchor106
open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskLeadingCollapse
open DiskKernelRecursion DiskKernelInverse CayleyRowIdentity DiskWeightedInsertion
variable {K : Type*} [Field K]

def SrecAtAux (s : ℕ → ℕ → K) (a : ℕ) : List ℕ → List ℕ → K
  | [], _ => 1
  | j :: t, B =>
      if j ∈ B then
        (sp s a j + ((B.take (B.idxOf j)).map fun b => sp s b j).sum) *
          SrecAtAux s a t (B.erase j)
      else 0

def SrecAt (s : ℕ → ℕ → K) (a : ℕ) (A B : List ℕ) : K :=
  SrecAtAux s a A.reverse B

theorem SrecAt_one_aux (s : ℕ → ℕ → K) (A B : List ℕ) :
    SrecAtAux s 1 A B = SrecAux s A B := by
  induction A generalizing B with
  | nil => rfl
  | cons j t ih =>
    simp only [SrecAtAux, SrecAux]
    split <;> simp [ih]

theorem SrecAt_one (s : ℕ → ℕ → K) (A B : List ℕ) :
    SrecAt s 1 A B = Srec s A B :=
  SrecAt_one_aux s A.reverse B

theorem left_last (s : ℕ → ℕ → K) (a : ℕ) (A L R : List ℕ) (j : ℕ)
    (hj : j ∉ L) :
    SrecAt s a (A ++ [j]) (L ++ j :: R) =
      (sp s a j + (L.map fun b => sp s b j).sum) * SrecAt s a A (L ++ R) := by
  have ht : (L ++ j :: R).take ((L ++ j :: R).idxOf j) = L := by
    rw [List.idxOf_append_of_notMem hj]
    simp
  have he : (L ++ j :: R).erase j = L ++ R := by
    rw [List.erase_append_right _ hj]
    simp
  unfold SrecAt
  rw [List.reverse_append]
  change SrecAtAux s a (j :: A.reverse) (L ++ j :: R) = _
  rw [SrecAtAux, if_pos (by simp), ht, he]

theorem right_last (s : ℕ → ℕ → K) (a : ℕ) (U V B : List ℕ) (j : ℕ)
    (hn : (U ++ j :: V).Nodup) (hp : (U ++ j :: V).Perm (B ++ [j])) :
    SrecAt s a (U ++ j :: V) (B ++ [j]) =
      (sp s a j + (U.map fun i => sp s i j).sum) * SrecAt s a (U ++ V) B := by
  induction V using List.reverseRecOn generalizing B with
  | nil =>
    have hj := DiskKernelRecursion.last_not_prefix U j hn
    have hBj := DiskKernelRecursion.last_not_prefix B j (hp.nodup_iff.mp hn)
    rw [left_last s a U B [] j hBj]
    have hperm : U.Perm B := by
      have he := hp.erase j
      simpa [List.erase_append_right _ hj, List.erase_append_right _ hBj] using he
    rw [(hperm.map (fun i => sp s i j)).sum_eq]
    simp
  | append_singleton V i ih =>
    have hshape : U ++ j :: (V ++ [i]) = (U ++ j :: V) ++ [i] := by simp
    have hi := DiskKernelRecursion.last_not_prefix (U ++ j :: V) i (hshape ▸ hn)
    have hij : i ≠ j := by intro h; subst i; exact hi (by simp)
    have hiB : i ∈ B := by
      have hmem := hp.mem_iff.mp (show i ∈ U ++ j :: (V ++ [i]) by simp)
      simpa [hij] using hmem
    obtain ⟨L, R, rfl⟩ := DiskKernelRecursion.split_of_mem i B hiB
    have hnB : (L ++ i :: R).Nodup := (hp.nodup_iff.mp hn).of_append_left
    have hiL : i ∉ L := by
      intro h
      exact (List.nodup_append.mp hnB).2.2 i h i (by simp) rfl
    have hsmall : (U ++ j :: V).Perm ((L ++ R) ++ [j]) := by
      have he := hp.erase i
      rw [hshape, List.erase_append_right _ hi] at he
      rw [List.erase_append_left [j] (show i ∈ L ++ i :: R by simp),
        List.erase_append_right _ hiL] at he
      simpa using he
    have hnsmall : (U ++ j :: V).Nodup := (hshape ▸ hn).of_append_left
    have hleft := left_last s a (U ++ j :: V) L (R ++ [j]) i hiL
    have hright := left_last s a (U ++ V) L R i hiL
    rw [hshape]
    have hbshape : (L ++ i :: R) ++ [j] = L ++ i :: (R ++ [j]) := by simp
    rw [hbshape, hleft]
    have he := ih (L ++ R) hnsmall hsmall
    simp only [List.append_assoc] at he
    rw [he]
    have hashape : U ++ (V ++ [i]) = (U ++ V) ++ [i] := by simp
    rw [hashape, hright]
    ring

theorem anchored_insertion (s : ℕ → ℕ → K) (a x b : ℕ) (M B : List ℕ)
    (hx : x ≠ a) (hr : Regular s (a :: (M ++ [b]))) :
    ((cuts B).map fun p =>
      (sp s a x + (p.1.map fun i => sp s i x).sum) *
      (phi s (a :: (M ++ [b])) (a :: (p.1 ++ x :: p.2))).1).sum =
        if b = x then (phi s (a :: M) (a :: B)).1 else 0 := by
  have h := weighted_current_edges s x a b M (a :: B) hr
  simp only [if_neg (Ne.symm hx), sub_zero] at h
  rw [weighted, weighted_cuts, insert_cuts, ← List.sum_map_mul_left,
    ← CayleyRowIdentity.sum_map_add] at h
  convert h using 1
  congr 1
  apply List.map_congr_left
  intro p _
  have he : (p.1.map (sp s x)).sum = (p.1.map fun i => sp s i x).sum := by
    congr 1
    apply List.map_congr_left
    intro i _
    exact sp_comm s x i
  rw [he, sp_comm s x a]
  ring

theorem inverse_aux (s : ℕ → ℕ → K) (a : ℕ) : ∀ n : ℕ, ∀ β δ : List ℕ,
    δ.length = n → δ.Nodup → a ∉ δ → β.Perm δ → Regular s (a :: β) →
    (δ.permutations'.map fun γ =>
      (phi s (a :: β) (a :: γ)).1 * SrecAt s a γ δ).sum =
      if β = δ then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β δ hn hd ha hp hr
    cases δ using List.reverseRecOn with
    | nil =>
      have hβ : β = [] := List.Perm.eq_nil hp
      subst β
      simp [phi_single, SrecAt, SrecAtAux, List.permutations']
    | append_singleton D j _ =>
      have hj := DiskKernelRecursion.last_not_prefix D j hd
      have hja : j ≠ a := by intro h; subst j; exact ha (by simp)
      have hD : D.Nodup := hd.of_append_left
      have hDa : a ∉ D := fun h => ha (List.mem_append_left _ h)
      have hβnd : β.Nodup := hp.nodup_iff.mpr hd
      have hβne : β ≠ [] := by
        intro h; subst β
        have he := hp.length_eq
        simp at he
      obtain ⟨U, b, hβ⟩ : ∃ U b, β = U ++ [b] := by
        exact ⟨β.dropLast, β.getLast hβne,
          (List.dropLast_concat_getLast hβne).symm⟩
      subst β
      rw [sum_permutations_snoc]
      have inner : ∀ C ∈ D.permutations',
          (((cuts C).map fun p =>
            (phi s (a :: (U ++ [b])) (a :: (p.1 ++ j :: p.2))).1 *
              SrecAt s a (p.1 ++ j :: p.2) (D ++ [j])).sum) =
            (if b = j then (phi s (a :: U) (a :: C)).1 else 0) * SrecAt s a C D := by
        intro C hC
        have hCp : C.Perm D := List.mem_permutations'.mp hC
        have ht : (((cuts C).map fun p =>
            (phi s (a :: (U ++ [b])) (a :: (p.1 ++ j :: p.2))).1 *
              SrecAt s a (p.1 ++ j :: p.2) (D ++ [j])).sum) =
            (((cuts C).map fun p =>
              (sp s a j + (p.1.map fun i => sp s i j).sum) *
                (phi s (a :: (U ++ [b])) (a :: (p.1 ++ j :: p.2))).1).sum) *
              SrecAt s a C D := by
          rw [← List.sum_map_mul_right]
          congr 1
          apply List.map_congr_left
          intro p hpC
          have hpc : (p.1 ++ p.2).Perm D := (mem_cuts.mp hpC) ▸ hCp
          have hin := inserted_perm j hpc
          rw [right_last s a p.1 p.2 D j (hin.nodup_iff.mpr hd) hin,
            mem_cuts.mp hpC]
          ring
        rw [ht, anchored_insertion s a j b U C hja hr]
      have he : (D.permutations'.map fun C =>
          (((cuts C).map fun p =>
            (phi s (a :: (U ++ [b])) (a :: (p.1 ++ j :: p.2))).1 *
              SrecAt s a (p.1 ++ j :: p.2) (D ++ [j])).sum)).sum =
          (D.permutations'.map fun C =>
            (if b = j then (phi s (a :: U) (a :: C)).1 else 0) * SrecAt s a C D).sum := by
        congr 1
        exact List.map_congr_left inner
      rw [he]
      by_cases hb : b = j
      · subst b
        simp only [ite_true]
        have hjU := DiskKernelRecursion.last_not_prefix U j hβnd
        have hpU : U.Perm D := by
          have he := hp.erase j
          simpa [List.erase_append_right _ hjU, List.erase_append_right _ hj] using he
        have hrU : Regular s (a :: U) := regular_sublist s hr (by
          have h : (a :: U) ++ [j] = a :: (U ++ [j]) := by simp
          rw [← h]
          exact List.sublist_append_left _ _)
        rw [ih D.length (by simp only [List.length_append, List.length_cons,
          List.length_nil] at hn; omega) U D rfl hD hDa hpU hrU]
        simp
      · have hne : U ++ [b] ≠ D ++ [j] := by
          intro h
          have he := congrArg List.getLast? h
          exact hb (by simpa using he)
        simp [hb, hne]

theorem inverse (s : ℕ → ℕ → K) (a : ℕ) (β δ : List ℕ)
    (hd : δ.Nodup) (ha : a ∉ δ) (hp : β.Perm δ) (hr : Regular s (a :: β)) :
    (δ.permutations'.map fun γ =>
      (phi s (a :: β) (a :: γ)).1 * SrecAt s a γ δ).sum =
      if β = δ then 1 else 0 :=
  inverse_aux s a δ.length β δ rfl hd ha hp hr

end YMEYM.KLTArbitraryAnchor106
