import YMEYM.DiskLeadingDuality

/-! Collapse the actual amputated leading disk integral to the BG double
current with a common first letter. The special root is never divided by. -/
set_option autoImplicit false
namespace YMEYM.DiskLeadingCollapse
open DiskPeriodBG DiskPeriodHomogeneity DiskKernelRows CayleyRowIdentity
variable {K : Type*} [Field K]

theorem decomp2_cons (x : ℕ) (A : List ℕ) (h : A ≠ []) :
    decomp2 (x::A) = ([x],A)::(decomp2 A).map (fun p => (x::p.1,p.2)) := by
  cases A with
  | nil => exact (h rfl).elim
  | cons a t => rfl

theorem decomp2_snoc (A : List ℕ) (x : ℕ) (h : A ≠ []) :
    decomp2 (A++[x]) = (decomp2 A).map (fun p => (p.1,p.2++[x])) ++ [(A,[x])] := by
  induction A with
  | nil => exact (h rfl).elim
  | cons a A ih =>
    cases A with
    | nil => rfl
    | cons b t =>
      simp only [List.cons_append] at ih
      rw [List.cons_append,List.cons_append,decomp2,
        ih (by simp),decomp2]
      simp [List.map_append,List.map_map,Function.comp_def]

theorem phi_zero_missing (s : ℕ → ℕ → K) (A B : List ℕ) (i : ℕ)
    (ha : i ∉ A) (hb : i ∈ B) : phi s A B=(0,0) :=
  phi_zero_of_not_perm s (fun hp => ha (hp.mem_iff.mp hb))

theorem phi_zero_length (s : ℕ → ℕ → K) (A B : List ℕ) (h : A.length ≠ B.length) :
    phi s A B=(0,0) := phi_zero_of_not_perm s (fun hp => h hp.length_eq.symm)

theorem head_mem_left {a : ℕ} {A : List ℕ} {p : List ℕ × List ℕ}
    (hp : p ∈ decomp2 (a::A)) : a ∈ p.1 := by
  obtain ⟨hne,_,he⟩ := decomp2_spec _ _ hp
  cases h1 : p.1 with
  | nil => exact (hne h1).elim
  | cons b t =>
    rw [h1,List.cons_append] at he
    have hb := (List.cons.inj he).1
    simp [hb]

theorem head_not_right {a : ℕ} {A : List ℕ} {p : List ℕ × List ℕ}
    (ha : a ∉ A) (hp : p ∈ decomp2 (a::A)) : a ∉ p.2 := by
  obtain ⟨hne,_,he⟩ := decomp2_spec _ _ hp
  cases h1 : p.1 with
  | nil => exact (hne h1).elim
  | cons b t =>
    rw [h1,List.cons_append] at he
    have ht := (List.cons.inj he).2
    intro h
    exact ha (ht ▸ List.mem_append_right t h)

theorem numerator_collapse (s : ℕ → ℕ → K) (a x : ℕ) (u v : List ℕ)
    (ha : a ∉ u) (hx : x ∉ a::u) :
    (numer s ((a::u)++[x]) (x::a::v)).1 = -(phi s (a::u) (a::v)).1 := by
  have hxa : a ≠ x := by intro h; subst a; exact hx (by simp)
  have zleft : ∀ A : List ℕ, (∀ i ∈ A,i ∈ a::u) → ∀ B : List ℕ, x∈B → phi s A B=(0,0) := by
    intro A hA B hB
    exact phi_zero_missing s A B x (fun h => hx (hA x h)) hB
  have inner : ∀ p ∈ decomp2 (a::u),
      (((decomp2 (x::a::v)).map fun q =>
        (phi s p.1 q.1).1*(phi s (p.2++[x]) q.2).1 -
        (phi s p.1 q.2).1*(phi s (p.2++[x]) q.1).1).sum)=0 := by
    intro p hp
    obtain ⟨hp1,hp2,hpEq⟩ := decomp2_spec _ _ hp
    have hsub : ∀ i ∈ p.1,i ∈ a::u := by
      intro i hi
      exact hpEq ▸ List.mem_append_left p.2 hi
    rw [decomp2_cons x (a::v) (by simp)]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    have hz := zleft p.1 hsub [x] (by simp)
    have hz' := phi_zero_length s (p.2++[x]) [x] (by
      have h := List.length_pos_iff.mpr hp2
      simp only [List.length_append,List.length_cons,List.length_nil];omega)
    rw [hz,hz']
    simp only [zero_mul,mul_zero,sub_zero,zero_add]
    apply List.sum_eq_zero
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    rw [zleft p.1 hsub (x::q.1) (by simp)]
    have ha' : a ∉ p.2++[x] := by simp [head_not_right ha hp,hxa]
    rw [phi_zero_missing s (p.2++[x]) (x::q.1) a ha'
      (by simp [head_mem_left hq])]
    simp
  have last : (((decomp2 (x::a::v)).map fun q =>
        (phi s (a::u) q.1).1*(phi s [x] q.2).1 -
        (phi s (a::u) q.2).1*(phi s [x] q.1).1).sum) =
      -(phi s (a::u) (a::v)).1 := by
    rw [decomp2_cons x (a::v) (by simp)]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
    rw [phi_zero_missing s (a::u) [x] x hx (by simp),phi_single s x x]
    simp only [ite_true,zero_mul,mul_one,zero_sub]
    have hz : (((decomp2 (a::v)).map fun q =>
        (phi s (a::u) (x::q.1)).1*(phi s [x] q.2).1 -
        (phi s (a::u) q.2).1*(phi s [x] (x::q.1)).1).sum)=0 := by
      apply List.sum_eq_zero
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      rw [phi_zero_missing s (a::u) (x::q.1) x hx (by simp)]
      rw [phi_zero_length s [x] (x::q.1) (by
        have h := List.length_pos_iff.mpr (decomp2_spec _ _ hq).1
        simp only [List.length_cons,List.length_nil];omega)]
      simp
    rw [hz,add_zero]
  simp only [numer,numerAux,quadPart,fst_list_sum,List.map_map,Function.comp_def]
  rw [decomp2_snoc (a::u) x (by simp)]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.map_map,Function.comp_def]
  rw [last]
  have hz : (((decomp2 (a::u)).map fun p =>
      (((decomp2 (x::a::v)).map fun q =>
        (phi s p.1 q.1).1*(phi s (p.2++[x]) q.2).1 -
        (phi s p.1 q.2).1*(phi s (p.2++[x]) q.1).1).sum)).sum)=0 := by
    exact List.sum_eq_zero (by
      intro t ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact inner p hp)
  rw [hz,zero_add]

/-- The sign is fixed by the literal amputated recursion. No null-root
propagator is evaluated or cancelled here. -/
theorem Z0_eq_neg_current (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β γ : List ℕ) (hb : β ∈ columns n) :
    Z0 n s β γ = -(phi s (1::β) (1::γ)).1 := by
  have hp : β.Perm (hardLabels n) := List.mem_permutations'.mp hb
  apply numerator_collapse
  · intro h
    have h' := List.mem_range'_1.mp (hp.mem_iff.mp h)
    omega
  · intro h
    rcases List.mem_cons.mp h with h | h
    · omega
    · have h' := List.mem_range'_1.mp (hp.mem_iff.mp h)
      omega

/-- Rewrite the actual ZS chain as the usual BG/KLT contraction. Equality
of this contraction to the identity is a separate all-length theorem. -/
theorem ZS_eq_current_kernel (s : ℕ → ℕ → K) (n : ℕ) (hn : 4 ≤ n)
    (β δ : List ℕ) (hb : β ∈ columns n) :
    ZS n s β δ = ((columns n).map fun γ =>
      (phi s (1::β) (1::γ)).1 * Srec s γ δ).sum := by
  unfold ZS
  congr 1
  apply List.map_congr_left
  intro γ _
  rw [Z0_eq_neg_current s n hn β γ hb]
  simp [Smat]

end YMEYM.DiskLeadingCollapse
