import YMEYM.DiskKernelRecursion

/-! Invert the actual leading BG matrix by the literal momentum kernel. -/
set_option autoImplicit false
namespace YMEYM.DiskKernelInverse
open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskLeadingCollapse DiskKernelRecursion
open CayleyRowIdentity
variable {K : Type*} [Field K]

theorem permutationsAux_cuts (j : ℕ) (B : List ℕ) :
    List.permutations'Aux j B=(cuts B).map (fun p => p.1++j::p.2) := by
  induction B with
  | nil => rfl
  | cons b B ih => simp [List.permutations'Aux,cuts_cons,ih,List.map_map,Function.comp_def]

theorem sum_permutations_snoc (j : ℕ) (B : List ℕ) (f : List ℕ → K) :
    ((B++[j]).permutations'.map f).sum=
      (B.permutations'.map fun C => ((cuts C).map fun p => f (p.1++j::p.2)).sum).sum := by
  have hp : (B++[j]).Perm (j::B) := List.perm_append_comm
  rw [(hp.permutations'.map f).sum_eq]
  change (((B.permutations').flatMap (List.permutations'Aux j)).map f).sum=_
  rw [sum_map_flatMap]
  simp only [permutationsAux_cuts,List.map_map,Function.comp_def]

theorem inserted_perm (j : ℕ) {L R B : List ℕ} (hp : (L++R).Perm B) :
    (L++j::R).Perm (B++[j]) := by
  have h : (j::R).Perm (R++[j]) := by
    simpa using (show ([j]++R).Perm (R++[j]) from List.perm_append_comm)
  exact ((h.append_left L).trans (by simpa [List.append_assoc] using hp.append_right [j]))

theorem inverse_aux (s : ℕ → ℕ → K) : ∀ n : ℕ, ∀ β δ : List ℕ,
    δ.length=n → δ.Nodup → 1∉δ → β.Perm δ → Regular s (1::β) →
    (δ.permutations'.map fun γ => (phi s (1::β) (1::γ)).1*Srec s γ δ).sum=
      if β=δ then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β δ hn hd h1 hp hr
    cases δ using List.reverseRecOn with
    | nil =>
      have hβ : β=[] := List.Perm.eq_nil hp
      subst β
      simp [phi_single,Srec,SrecAux,List.permutations']
    | append_singleton D j _ =>
      have hj := last_not_prefix D j hd
      have hj1 : j≠1 := by intro h;subst j;exact h1 (by simp)
      have hD : D.Nodup := hd.of_append_left
      have hD1 : 1∉D := fun h => h1 (List.mem_append_left _ h)
      have hβnd : β.Nodup := hp.nodup_iff.mpr hd
      have hβne : β≠[] := by
        intro h;subst β
        have he := hp.length_eq
        simp at he
      obtain ⟨U,b,hβ⟩ : ∃ U b,β=U++[b] := by
        exact ⟨β.dropLast,β.getLast hβne,(List.dropLast_concat_getLast hβne).symm⟩
      subst β
      rw [sum_permutations_snoc]
      have inner : ∀ C ∈ D.permutations',
          (((cuts C).map fun p =>
            (phi s (1::(U++[b])) (1::(p.1++j::p.2))).1*Srec s (p.1++j::p.2) (D++[j])).sum) =
            (if b=j then (phi s (1::U) (1::C)).1 else 0)*Srec s C D := by
        intro C hC
        have hCp : C.Perm D := List.mem_permutations'.mp hC
        have ht : (((cuts C).map fun p =>
            (phi s (1::(U++[b])) (1::(p.1++j::p.2))).1*Srec s (p.1++j::p.2) (D++[j])).sum) =
            (((cuts C).map fun p =>
              (sp s 1 j+(p.1.map fun i => sp s i j).sum)*
              (phi s (1::(U++[b])) (1::(p.1++j::p.2))).1).sum)*Srec s C D := by
          rw [← List.sum_map_mul_right]
          congr 1
          apply List.map_congr_left
          intro p hpC
          have hpc : (p.1++p.2).Perm D := (mem_cuts.mp hpC) ▸ hCp
          have hin := inserted_perm j hpc
          rw [right_last s p.1 p.2 D j (hin.nodup_iff.mpr hd) hin,mem_cuts.mp hpC]
          ring
        rw [ht,anchored_insertion s j b U C hj1 hr]
      have he : (D.permutations'.map fun C =>
          (((cuts C).map fun p =>
            (phi s (1::(U++[b])) (1::(p.1++j::p.2))).1*Srec s (p.1++j::p.2) (D++[j])).sum)).sum =
          (D.permutations'.map fun C =>
            (if b=j then (phi s (1::U) (1::C)).1 else 0)*Srec s C D).sum := by
        congr 1
        exact List.map_congr_left inner
      rw [he]
      by_cases hb : b=j
      · subst b
        simp only [ite_true]
        have hjU := last_not_prefix U j hβnd
        have hpU : U.Perm D := by
          have he := hp.erase j
          simpa [List.erase_append_right _ hjU,List.erase_append_right _ hj] using he
        have hrU : Regular s (1::U) := regular_sublist s hr (by
          have h : (1::U)++[j]=1::(U++[j]) := by simp
          rw [← h]
          exact List.sublist_append_left _ _)
        rw [ih D.length (by simp only [List.length_append,List.length_cons,List.length_nil] at hn;omega)
          U D rfl hD hD1 hpU hrU]
        simp
      · have hne : U++[b] ≠ D++[j] := by
          intro h
          have he := congrArg List.getLast? h
          exact hb (by simpa using he)
        simp [hb,hne]

theorem inverse (s : ℕ → ℕ → K) (β δ : List ℕ)
    (hd : δ.Nodup) (h1 : 1∉δ) (hp : β.Perm δ) (hr : Regular s (1::β)) :
    (δ.permutations'.map fun γ => (phi s (1::β) (1::γ)).1*Srec s γ δ).sum=
      if β=δ then 1 else 0 := inverse_aux s δ.length β δ rfl hd h1 hp hr

/-- The actual all-multiplicity zero-order period chain. The domain belongs
to the generic BG current; singular collinear substitutions are not covered. -/
theorem ZS_identity (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n) (β δ : List ℕ)
    (hβ : β ∈ columns n) (hδ : δ ∈ columns n) (hr : Regular s (1::β)) :
    ZS n s β δ = if β=δ then 1 else 0 := by
  rw [ZS_eq_current_kernel s n hn β δ hβ]
  have hpβ : β.Perm (hardLabels n) := List.mem_permutations'.mp hβ
  have hpδ : δ.Perm (hardLabels n) := List.mem_permutations'.mp hδ
  have hs := (hpδ.permutations'.map
    (fun γ => (phi s (1::β) (1::γ)).1*Srec s γ δ)).sum_eq
  change (((hardLabels n).permutations').map fun γ =>
    (phi s (1::β) (1::γ)).1*Srec s γ δ).sum=_
  rw [← hs]
  apply inverse s β δ (hpδ.nodup_iff.mpr List.nodup_range') _
    (hpβ.trans hpδ.symm) hr
  intro h
  have hb := List.mem_range'_1.mp (hpδ.mem_iff.mp h)
  omega

end YMEYM.DiskKernelInverse
