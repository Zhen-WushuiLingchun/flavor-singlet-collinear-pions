import YMEYM.CayleyGramDeformation
import YMEYM.OrdinarySourceScaling

/-!
Remove the auxiliary even-subset exclusions from the actual cross-term theorem.
No bound on the dimension, no distinctness of physical momenta, and no
nonzero even-subset norm is imposed. Odd subset norms needed by recursive
currents remain nonzero at the specialization endpoint.
-/
set_option autoImplicit false

namespace YMEYM.CayleyCrossTermExtension
noncomputable section
open CayleyTrees CayleySingleSoft CayleyRowIdentity CayleyPairingSpecialization
  DiskKernelRows DiskOrdinaryAllN OrdinarySourceScaling

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

theorem subperm_map {α β : Type*} (f : α → β) {a b : List α} (h : List.Subperm a b) :
    List.Subperm (a.map f) (b.map f) := by
  obtain ⟨c, hca, hcb⟩ := h
  exact ⟨c.map f, hca.map f, hcb.map f⟩

/-- Only odd recursive denominators enter the endpoint regularity assumption. -/
theorem crossTermVanishes_of_oddSubwords
    (hsymm : ∀ v w, B v w = B w v) (S : List V) (a : V)
    (heven : S.length % 2 = 0) (hnull : ∀ v ∈ S, B v v = 0)
    (hr : OddSubwords B id S) : CrossTermVanishes B S a := by
  let p : Option (Fin S.length) → V := fun i => match i with
    | none => a
    | some j => S[j]
  let w : List (Option (Fin S.length)) := (List.finRange S.length).map some
  have hmap : w.map p = S := by
    simp only [w, List.map_map, Function.comp_def, p]
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have hw : w.Nodup := (List.nodup_finRange S.length).map (Option.some_injective _)
  have hlen : w.length = S.length := by simp [w]
  have hz := CayleyGramDeformation.crossTermVanishes_labeled B p hsymm w none hw
    (by omega) (fun i hi => hnull (p i) (hmap ▸ List.mem_map.mpr ⟨i, hi, rfl⟩))
    (by
      intro c hc h3 ho
      have hc' := subperm_map p hc
      rw [hmap] at hc'
      simpa using hr (c.map p) hc' (by simpa using h3) (by simpa using ho))
  simpa only [hmap, p] using hz

theorem crossTermVanishes_on_infixes
    (hsymm : ∀ v w, B v w = B w v) {S : List V}
    (hnull : ∀ v ∈ S, B v v = 0) (hr : OddSubwords B id S) (a : V) :
    ∀ c : List V, c <:+: S → c.length % 2 = 0 → CrossTermVanishes B c a := by
  intro c hc ho
  exact crossTermVanishes_of_oddSubwords B hsymm c a ho
    (fun v hv => hnull v (hc.sublist.subset hv)) (hr.mono B id hc.sublist.subperm)

theorem rowSumNumer_eq_zero_of_oddSubwords {S : List V} {a : V}
    (hsymm : ∀ v w, B v w = B w v) (hnull : ∀ v ∈ S, B v v = 0)
    (ha : B a a = 0) (heven : Even S.length) (hrowreg : RowReg B S)
    (hr : OddSubwords B id S) : rowSumNumer B S a = 0 := by
  apply rowSumNumer_eq_zero B hsymm hnull ha heven hrowreg
  intro c hc ho
  exact crossTermVanishes_on_infixes B hsymm hnull hr a c hc (Nat.even_iff.mp ho)

theorem ordinarySource_eq_zero_of_oddSubwords
    (n : ℕ) (hn : 4 ≤ n) (heven : Even n) (k : ℕ → V) (P : V)
    (hsymm : ∀ v w, B v w = B w v) (hx : B (k 1) (k 1) = 0)
    (hnull : ∀ l ∈ hardLabels n, B (k l) (k l) = 0) (hP : B P P = 0)
    (hcons : k 1 + ((hardLabels n).map k).sum + P = 0)
    (hrowreg : RowReg B ((hardLabels n).map k))
    (hregE0 : ∀ l ∈ hardLabels n, ∀ r ∈ orderings n l, Reg B (k 1 :: r.map k ++ [(0 : V)]))
    (hregSoft : ∀ l ∈ hardLabels n, ∀ r ∈ orderings n l, Reg B (r.map k ++ [P] ++ [(0 : V)]))
    (hr : OddSubwords B id ((hardLabels n).map k)) :
    DiskOrdinaryNormalized.ordinarySource B k P n = 0 := by
  apply ordinarySource_eq_zero_of_cross B n hn heven k P hsymm hx hnull hP hcons
    hrowreg hregE0 hregSoft
  intro S' hS' ho
  apply crossTermVanishes_on_infixes B hsymm (S := (hardLabels n).map k) _ hr P S' hS'
    (Nat.even_iff.mp ho)
  intro v hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
  exact hnull l hl

end
end YMEYM.CayleyCrossTermExtension
