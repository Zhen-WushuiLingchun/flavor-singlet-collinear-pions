import YMEYM.ActualVectorCyclic283YM
import YMEYM.TensorWardF4285Field
import YMEYM.TensorGenerators275
import YMEYM.TensorWardYM282Gauge
import YMEYM.TensorWardYM282Sums

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/continuations/g2-ym-row-moments-20261003/ActualYMCovariant20261003.lean`.
Original SHA-256 `220c8e764e699e4f9c59e45b1e82cc4705cda13f7b8ab5a4d7cfc307c6016f56`. -/

set_option autoImplicit false

namespace YMEYM.ActualYMCovariant20261003

open Matrix TensorGenerators275 TensorWardYM282 TensorWardF4285

variable {K σ : Type*} [Field K] [Fintype σ]

def fieldWith (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (u : List ℕ) : Matrix σ σ K :=
  fieldRawWith p J u * G

def quadraticField (G : Matrix σ σ K) (J : List ℕ → σ → K)
    (u : List ℕ) : Matrix σ σ K :=
  -(sum2 u fun x y => wedge (J x) (J y)) * G

def divergenceWith (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (u : List ℕ) : σ → K :=
  fieldWith G p J u *ᵥ mom p u +
    sum2 u fun x y => fieldWith G p J x *ᵥ J y - fieldWith G p J y *ᵥ J x

theorem wedge_action (G : Matrix σ σ K) (a b v : σ → K) :
    wedge a b *ᵥ (G *ᵥ v) = dot G b v • a - dot G a v • b := by
  rw [wedge, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, op_smul_eq_smul]
  rfl

def actionHom (G : Matrix σ σ K) (v : σ → K) :
    Matrix σ σ K →+ (σ → K) :=
  AddMonoidHom.mk' (fun A => A *ᵥ (G *ᵥ v))
    (fun A B => Matrix.add_mulVec A B (G *ᵥ v))

theorem sum2_action (G : Matrix σ σ K) (u : List ℕ)
    (f : List ℕ → List ℕ → Matrix σ σ K) (v : σ → K) :
    sum2 u f *ᵥ (G *ᵥ v) = sum2 u fun x y => f x y *ᵥ (G *ᵥ v) :=
  sum2_map_hom (actionHom G v) u f

theorem fieldWith_action (G : Matrix σ σ K) (p : ℕ → σ → K)
    (J : List ℕ → σ → K) (u : List ℕ) (v : σ → K) :
    fieldWith G p J u *ᵥ v =
      wedge (mom p u) (J u) *ᵥ (G *ᵥ v) -
        sum2 u fun x y => wedge (J x) (J y) *ᵥ (G *ᵥ v) := by
  rw [fieldWith, ← Matrix.mulVec_mulVec, fieldRawWith, Matrix.sub_mulVec, sum2_action]

theorem quadraticField_action (G : Matrix σ σ K) (J : List ℕ → σ → K)
    (u : List ℕ) (v : σ → K) :
    quadraticField G J u *ᵥ v =
      -(sum2 u fun x y => wedge (J x) (J y) *ᵥ (G *ᵥ v)) := by
  rw [quadraticField, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, sum2_action]

theorem covariant_two {G : Matrix σ σ K} (hG : G.IsSymm)
    (A B P Q : σ → K) :
    -(wedge A B *ᵥ (G *ᵥ (P + Q))) +
        (wedge P A *ᵥ (G *ᵥ B) - wedge Q B *ᵥ (G *ᵥ A)) +
        (dot G Q B • A - dot G P A • B) = bin G A B P Q := by
  simp only [wedge_action, dot_add_right, dot_comm hG P B, dot_comm hG Q A,
    dot_comm hG B A, dot_comm hG B Q, dot_comm hG A P,
    bin]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem covariant_three {G : Matrix σ σ K} (hG : G.IsSymm)
    (A B C : σ → K) :
    -(wedge A B *ᵥ (G *ᵥ C)) + wedge B C *ᵥ (G *ᵥ A) = tri G A B C := by
  simp only [wedge_action, tri, dot_comm hG C A,
    dot_comm hG B A]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem sum3_neg {M : Type*} [AddCommGroup M] (u : List ℕ)
    (f : List ℕ → List ℕ → List ℕ → M) :
    (sum3 u fun a b c => -f a b c) = -sum3 u f := by
  have h := sum3_sub u (fun _ _ _ => (0 : M)) f
  simpa only [zero_sub, sum3_zero] using h

theorem numerWith_covariant {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (u : List ℕ) :
    numerWith G p J u =
      quadraticField G J u *ᵥ mom p u +
        (sum2 u fun x y => fieldWith G p J x *ᵥ J y - fieldWith G p J y *ᵥ J x) +
        (sum2 u fun x y =>
          dot G (mom p y) (J y) • J x - dot G (mom p x) (J x) • J y) := by
  have hF : (sum2 u fun x y => fieldWith G p J x *ᵥ J y - fieldWith G p J y *ᵥ J x) =
      (sum2 u fun x y =>
        wedge (mom p x) (J x) *ᵥ (G *ᵥ J y) -
          wedge (mom p y) (J y) *ᵥ (G *ᵥ J x)) +
      sum3 u (fun a b c =>
        -(wedge (J a) (J b) *ᵥ (G *ᵥ J c)) +
          wedge (J b) (J c) *ᵥ (G *ᵥ J a)) := by
    simp only [fieldWith_action]
    have hL := three_prefix u (fun a b c => wedge (J a) (J b) *ᵥ (G *ᵥ J c))
    have hR := three_suffix u (fun a b c => wedge (J b) (J c) *ᵥ (G *ᵥ J a))
    have hSplit : ∀ x y,
        (wedge (mom p x) (J x) *ᵥ (G *ᵥ J y) -
          sum2 x (fun a b => wedge (J a) (J b) *ᵥ (G *ᵥ J y))) -
        (wedge (mom p y) (J y) *ᵥ (G *ᵥ J x) -
          sum2 y (fun b c => wedge (J b) (J c) *ᵥ (G *ᵥ J x))) =
        (wedge (mom p x) (J x) *ᵥ (G *ᵥ J y) -
          wedge (mom p y) (J y) *ᵥ (G *ᵥ J x)) +
        (-sum2 x (fun a b => wedge (J a) (J b) *ᵥ (G *ᵥ J y)) +
          sum2 y (fun b c => wedge (J b) (J c) *ᵥ (G *ᵥ J x))) := by
      intros; abel
    simp_rw [hSplit]
    rw [sum2_add, sum2_add, sum2_neg_gen, hL, hR, sum3_add, sum3_neg]
  rw [numerWith_eq_sums, hF, quadraticField_action]
  have hQ : -(sum2 u fun x y => wedge (J x) (J y) *ᵥ (G *ᵥ mom p u)) =
      sum2 u fun x y => -(wedge (J x) (J y) *ᵥ (G *ᵥ (mom p x + mom p y))) := by
    rw [← sum2_neg_gen]
    apply sum2_congr
    intro x y hxy _ _
    rw [← hxy, mom_append]
  rw [hQ]
  have h2 := sum2_congr (u := u) (fun x y _ _ _ =>
    covariant_two hG (J x) (J y) (mom p x) (mom p y))
  have h3 := sum3_congr (u := u) (fun a b c _ _ _ _ =>
    covariant_three hG (J a) (J b) (J c))
  rw [sum2_add, sum2_add] at h2
  rw [← h2, ← h3]
  abel

theorem divergenceWith_defect {G : Matrix σ σ K} (hG : G.IsSymm)
    (p : ℕ → σ → K) (J : List ℕ → σ → K) (u : List ℕ) :
    divergenceWith G p J u =
      numerWith G p J u - dot G (mom p u) (mom p u) • J u +
        dot G (mom p u) (J u) • mom p u -
        (sum2 u fun x y =>
          dot G (mom p y) (J y) • J x - dot G (mom p x) (J x) • J y) := by
  rw [divergenceWith, fieldWith_action, wedge_action,
    numerWith_covariant hG, quadraticField_action]
  rw [dot_comm hG (J u) (mom p u)]
  abel

theorem actual_divergence_defect {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) {u : List ℕ} (hu : u ≠ [])
    (hk : ∀ i ∈ u, dot G (p i) (p i) = 0)
    (he : ∀ i ∈ u, dot G (p i) (e i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: u → 2 ≤ v.length → v.length < u.length →
      dot G (mom p v) (mom p v) ≠ 0) :
    divergenceWith G p (current G p e) u =
      numer G p e u - dot G (mom p u) (mom p u) • current G p e u := by
  rw [divergenceWith_defect hG, dot_mom_current_eq_zero hG p e hu hk he hreg,
    zero_smul, add_zero]
  have hz : (sum2 u fun x y =>
      dot G (mom p y) (current G p e y) • current G p e x -
        dot G (mom p x) (current G p e x) • current G p e y) = 0 := by
    trans sum2 u (fun _ _ => (0 : σ → K))
    · apply sum2_congr
      intro x y hxy hx hy
      obtain ⟨⟨hxU, hxlt⟩, ⟨hyU, hylt⟩⟩ := split2_facts hxy hx hy
      have hLx := dot_mom_current_eq_zero hG p e hx
        (fun i hi => hk i (hxU.subset hi)) (fun i hi => he i (hxU.subset hi))
        (fun v hv hv2 hvl => hreg v (hv.trans hxU) hv2 (by omega))
      have hLy := dot_mom_current_eq_zero hG p e hy
        (fun i hi => hk i (hyU.subset hi)) (fun i hi => he i (hyU.subset hi))
        (fun v hv hv2 hvl => hreg v (hv.trans hyU) hv2 (by omega))
      rw [hLx, hLy, zero_smul, zero_smul, sub_self]
    · exact sum2_zero u
  rw [hz, sub_zero]
  rfl

theorem actual_covariant_eom {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) {u : List ℕ} (hu : u ≠ [])
    (hk : ∀ i ∈ u, dot G (p i) (p i) = 0)
    (he : ∀ i ∈ u, dot G (p i) (e i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: u → 2 ≤ v.length →
      dot G (mom p v) (mom p v) ≠ 0) :
    divergenceWith G p (current G p e) u = 0 := by
  rw [actual_divergence_defect hG p e hu hk he
    (fun v hv hv2 _ => hreg v hv hv2),
    mul_current_eq_numer G p e hu hk (fun h2 => hreg u (by simp) h2),
    sub_self]

theorem actual_amputated_divergence {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) {u : List ℕ} (hu : u ≠ [])
    (hk : ∀ i ∈ u, dot G (p i) (p i) = 0)
    (he : ∀ i ∈ u, dot G (p i) (e i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: u → 2 ≤ v.length → v.length < u.length →
      dot G (mom p v) (mom p v) ≠ 0)
    (hroot : dot G (mom p u) (mom p u) = 0) :
    divergenceWith G p (current G p e) u = numer G p e u := by
  rw [actual_divergence_defect hG p e hu hk he hreg, hroot, zero_smul, sub_zero]

theorem fieldWith_actual (G : Matrix σ σ K) (p e : ℕ → σ → K) (u : List ℕ) :
    fieldWith G p (current G p e) u = field G p e u := rfl

end YMEYM.ActualYMCovariant20261003

