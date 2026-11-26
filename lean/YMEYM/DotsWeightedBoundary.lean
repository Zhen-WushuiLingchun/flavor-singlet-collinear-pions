import YMEYM.DotsWeightedLTransport

/-! Whole-block boundary transport. The algebraic assembly lemma below has
explicit local leaves; the actual theorem following it discharges them with
the proved BCJ-derived 079/233 straddle theorem on the full proper-regular
physical domain. It does not assume boundary factorisation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.DotsWeightedBoundary

noncomputable section

open DiskPeriodBG DiskKernelRows DiskTwoCurrentLinear DiskShufflePrimitive
open TDomainFactorisation240.BlockAlgebra DotsBlockAlgebraGeneral
open DotsWeightedLTransport

variable {K : Type*} [Field K]

theorem WS_splitSum (T : List ℕ) (f : List ℕ → K) (X : List ℕ) :
    ∀ F : List ℕ → List ℕ → List ℕ → K,
      WS T f (fun τ => splitSum (F τ) X) =
        splitSum (fun U V => WS T f (fun τ => F τ U V)) X := by
  induction X with
  | nil => intro F; simp [splitSum_nil, WS]
  | cons x X ih =>
    intro F
    simp only [splitSum_cons]
    rw [WS_add, ih]

theorem splitSum_proper (X : List ℕ) (hX : X ≠ []) (F : List ℕ → List ℕ → K) :
    splitSum F X = F [] X +
      splitSum (fun U V => if U = [] then 0 else F U V) X := by
  cases X with
  | nil => exact absurd rfl hX
  | cons x X =>
    simp only [splitSum_cons, List.cons_ne_nil, ite_true, ite_false, zero_add]

theorem splitSum_general_block (F : List ℕ → List ℕ → K)
    (P σ S : List ℕ) (hσ : σ ≠ []) :
    splitSum F (P ++ (σ ++ S)) =
      splitSum (fun U V => F U (V ++ (σ ++ S))) P + F P (σ ++ S) +
        splitSum (fun A B => if A = [] then 0 else F (P ++ A) (B ++ S)) σ +
        splitSum (fun U V => F (P ++ (σ ++ U)) V) S := by
  rw [splitSum_append, splitSum_append,
    splitSum_proper σ hσ (fun A B => F (P ++ A) (B ++ S))]
  simp only [List.append_nil]
  ring

variable {g : ℕ → ℕ} {κ : ℕ}

/-- Assembly of whole-block L transport and strictly internal local leaves.
The local leaves have two nonempty pieces, whereas the conclusion includes
all boundary splits and the actual collapsed `kd` weights. -/
theorem B_fact_of_local (t : ℕ → ℕ → K) (T σ : List ℕ) (f : List ℕ → K)
    (hTnd : T.Nodup) (hTne : T ≠ []) (hσ : σ.Perm T) (hf : Primitive f)
    (G : GoodB g κ T) (β δ : List ℕ)
    (hβ : β.Nodup) (hkβ : κ ∈ β) (hδ : δ.Nodup) (hkδ : κ ∈ δ)
    (hlocal : ∀ P S A B : List ℕ, P ++ κ :: S = β → A ++ B = σ → A ≠ [] → B ≠ [] →
      WS T f (fun τ => linearRec t (P.map g ++ A) (B ++ S.map g) (E g κ τ δ)) = 0)
    {e : ℕ} (he : e ≠ κ) :
    WS T f (fun τ => Bv t (g e) (E g κ σ β) (E g κ τ δ)) =
      f σ * Bv (ctab t g κ σ) e β δ := by
  have hσne : σ ≠ [] := by
    intro h
    subst σ
    exact hTne (by simpa using hσ.symm)
  obtain ⟨P, S, rfl⟩ := List.append_of_mem hkβ
  obtain ⟨hP, hS⟩ := not_mem_mid hβ
  rw [E_mid σ hP hS]
  unfold Bv
  simp only [splitSum_general_block _ _ σ _ hσne]
  rw [WS_add, WS_add, WS_add, WS_splitSum, WS_splitSum, WS_splitSum,
    splitSum_mid, splitSum_map, splitSum_map]
  have t1 : splitSum (fun U V => WS T f (fun τ =>
      kd t (g e) (V.map g ++ (σ ++ S.map g)) *
        linearRec t (U.map g) (V.map g ++ (σ ++ S.map g)) (E g κ τ δ))) P =
      f σ * splitSum (fun U V => kd (ctab t g κ σ) e (V ++ κ :: S) *
        linearRec (ctab t g κ σ) U (V ++ κ :: S) δ) P := by
    rw [← splitSum_mul]
    apply splitSum_congr
    intro U V hUV _
    have hU : κ ∉ U := fun m => hP (hUV ▸ List.mem_append_left _ m)
    have hV : κ ∉ V := fun m => hP (hUV ▸ List.mem_append_right _ m)
    have hw : U ++ (V ++ κ :: S) = P ++ κ :: S := by rw [← hUV, List.append_assoc]
    rw [WS_mul, ← E_free (σ := σ) hU, ← E_mid σ hV hS,
      L_fact t T σ f hTnd hTne hσ hf G δ U (V ++ κ :: S) hδ hkδ (hw ▸ hβ) (by simp),
      kd_E t σ he]
    ring
  have t2 : WS T f (fun τ => kd t (g e) (σ ++ S.map g) *
      linearRec t (P.map g) (σ ++ S.map g) (E g κ τ δ)) =
      f σ * (kd (ctab t g κ σ) e (κ :: S) *
        linearRec (ctab t g κ σ) P (κ :: S) δ) := by
    rw [WS_mul, ← E_free (σ := σ) hS, ← E_cons_k, ← E_free (σ := σ) hP,
      L_fact t T σ f hTnd hTne hσ hf G δ P (κ :: S) hδ hkδ hβ (by simp), kd_E t σ he]
    ring
  have t3 : splitSum (fun A B => WS T f (fun τ => if A = [] then 0 else
      kd t (g e) (B ++ S.map g) *
        linearRec t (P.map g ++ A) (B ++ S.map g) (E g κ τ δ))) σ = 0 := by
    calc
      _ = splitSum (fun _ _ => (0 : K)) σ := by
        apply splitSum_congr
        intro A B hAB hB
        by_cases hA : A = []
        · simp [hA, WS]
        · simp only [ite_eq_right hA]
          rw [WS_mul, hlocal P S A B rfl hAB hA hB, mul_zero]
      _ = 0 := splitSum_zero σ
  have t4 : splitSum (fun U V => WS T f (fun τ => kd t (g e) (V.map g) *
      linearRec t (P.map g ++ (σ ++ U.map g)) (V.map g) (E g κ τ δ))) S =
      f σ * splitSum (fun U V => kd (ctab t g κ σ) e V *
        linearRec (ctab t g κ σ) (P ++ κ :: U) V δ) S := by
    rw [← splitSum_mul]
    apply splitSum_congr
    intro U V hUV _
    have hU : κ ∉ U := fun m => hS (hUV ▸ List.mem_append_left _ m)
    have hV : κ ∉ V := fun m => hS (hUV ▸ List.mem_append_right _ m)
    have hw : (P ++ κ :: U) ++ V = P ++ κ :: S := by rw [← hUV]; simp
    rw [WS_mul, ← E_mid σ hP hU, ← E_free (σ := σ) hV,
      L_fact t T σ f hTnd hTne hσ hf G δ (P ++ κ :: U) V hδ hkδ (hw ▸ hβ) (by simp),
      kd_E t σ he]
    ring
  rw [t1, t2, t3, t4]
  ring

end

end YMEYM.DotsWeightedBoundary
