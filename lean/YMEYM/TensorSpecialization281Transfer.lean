import YMEYM.TensorSpecialization281Rel

/-! Declaration-level pruned copy (声明级裁剪副本).
Original path `formal/continuations/tensor-specialization-281/TensorSpecialization281Transfer.lean`.
Original SHA-256 `4f7ecbed99890aa62cc6248324396279812982013c282690231ac45d923187bd`. -/

set_option autoImplicit false

namespace YMEYM.TensorSpecialization281

open Matrix YMEYM.TensorGenerators275 LocalSpec

section Predicates

variable {K σ : Type*} [Field K] [Fintype σ]

def FlatReg (G : Matrix σ σ K) (p : ℕ → σ → K) (w : List ℕ) : Prop :=
  ∀ u : List ℕ, u <:+: w → 2 ≤ u.length → dot G (mom p u) (mom p u) ≠ 0

def NumerReg (G : Matrix σ σ K) (p : ℕ → σ → K) (w : List ℕ) : Prop :=
  ∀ u : List ℕ, u <:+: w → 2 ≤ u.length → u.length < w.length → dot G (mom p u) (mom p u) ≠ 0

variable {G : Matrix σ σ K} {p : ℕ → σ → K} {P : σ → K} {w u : List ℕ}

theorem FlatReg.infix (h : FlatReg G p w) (hu : u <:+: w) : FlatReg G p u :=
  fun v hv h2 => h v (hv.trans hu) h2

theorem NumerReg.flatReg (h : NumerReg G p w) (hu : u <:+: w) (hlt : u.length < w.length) :
    FlatReg G p u :=
  fun v hv h2 => h v (hv.trans hu) h2 (lt_of_le_of_lt hv.length_le hlt)

theorem ne_nil_of_two_le {u : List ℕ} (h : 2 ≤ u.length) : u ≠ [] := by
  rintro rfl
  simp at h

end Predicates

section Aux

variable {L σ : Type*} [Field L] [Fintype σ]

theorem numerWith_nil (G : Matrix σ σ L) (p : ℕ → σ → L) (J : List ℕ → σ → L) :
    numerWith G p J [] = 0 := by
  simp [numerWith, splits2_nil, splits3_nil]

end Aux

section Transfer

variable {A F K : Type*} [CommRing A] [Field F] [Field K] {S : LocalSpec A F K}
  {σ : Type*} [Fintype σ]
  {GF : Matrix σ σ F} {GK : Matrix σ σ K} {pF eF : ℕ → σ → F} {pK eK : ℕ → σ → K}

theorem numerWith_rel (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    {JF : List ℕ → σ → F} {JK : List ℕ → σ → K} {w : List ℕ}
    (hJ : ∀ x : List ℕ, x <:+: w → x ≠ [] → x.length < w.length → S.RelV (JF x) (JK x)) :
    S.RelV (numerWith GF pF JF w) (numerWith GK pK JK w) := by
  unfold numerWith
  refine (RelV.list_sum _ fun xy hxy => ?_).add (RelV.list_sum _ fun xyz hxyz => ?_)
  · obtain ⟨i1, i2⟩ := infix_of_mem_splits2 hxy
    obtain ⟨_, n1, n2⟩ := mem_splits2.1 hxy
    obtain ⟨l1, l2⟩ := length_lt_of_mem_splits2 hxy
    exact relV_bin hG (hJ _ i1 n1 l1) (hJ _ i2 n2 l2) (relV_mom hp _) (relV_mom hp _)
  · obtain ⟨i1, i2, i3⟩ := infix_of_mem_splits3 hxyz
    obtain ⟨_, n1, n2, n3⟩ := mem_splits3.1 hxyz
    obtain ⟨l1, l2, l3⟩ := length_lt_of_mem_splits3 hxyz
    exact relV_tri hG (hJ _ i1 n1 l1) (hJ _ i2 n2 l2) (hJ _ i3 n3 l3)

theorem currentFuel_rel (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) :
    ∀ (n : ℕ) (w : List ℕ), FlatReg GK pK w →
      S.RelV (currentFuel GF pF eF n w) (currentFuel GK pK eK n w)
  | 0, w, _ => by
    simp only [currentFuel]
    exact RelV.zero
  | n + 1, w, hw => by
    rw [currentFuel, currentFuel]
    split_ifs with h1
    · exact he _
    · by_cases h0 : w = []
      · subst h0
        rw [numerWith_nil, numerWith_nil, smul_zero, smul_zero]
        exact RelV.zero
      · have h2 : 2 ≤ w.length := by
          have := List.length_pos_of_ne_nil h0
          omega
        refine RelV.smul ((rel_dot hG (relV_mom hp w) (relV_mom hp w)).inv
          (hw w (List.infix_refl w) h2)) ?_
        exact numerWith_rel hG hp fun x hx _ _ => currentFuel_rel hG hp he n x (hw.infix hx)

theorem current_rel (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List ℕ} (hw : FlatReg GK pK w) :
    S.RelV (current GF pF eF w) (current GK pK eK w) :=
  currentFuel_rel hG hp he w.length w hw

theorem numer_rel (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List ℕ} (hw : NumerReg GK pK w) :
    S.RelV (numer GF pF eF w) (numer GK pK eK w) :=
  numerWith_rel hG hp fun _ hx _ hlt => current_rel hG hp he (hw.flatReg hx hlt)

theorem fieldRaw_rel (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List ℕ} (hw : FlatReg GK pK w) :
    S.RelM (fieldRaw GF pF eF w) (fieldRaw GK pK eK w) := by
  unfold fieldRaw
  refine (relM_wedge (relV_mom hp w) (current_rel hG hp he hw)).sub (RelM.list_sum _ fun xy hxy => ?_)
  obtain ⟨i1, i2⟩ := infix_of_mem_splits2 hxy
  exact relM_wedge (current_rel hG hp he (hw.infix i1)) (current_rel hG hp he (hw.infix i2))

theorem field_rel (hG : S.RelM GF GK) (hp : ∀ i, S.RelV (pF i) (pK i))
    (he : ∀ i, S.RelV (eF i) (eK i)) {w : List ℕ} (hw : FlatReg GK pK w) :
    S.RelM (field GF pF eF w) (field GK pK eK w) :=
  (fieldRaw_rel hG hp he hw).mul hG

variable {PF : σ → F} {PK : σ → K} {HF : Matrix σ σ F} {HK : Matrix σ σ K}

/- Declaration-level migration from `formal/continuations/tensor-specialization-281/TensorSpecialization281Transfer.lean`.
Original SHA-256 `4f7ecbed99890aa62cc6248324396279812982013c282690231ac45d923187bd`. -/

omit [Fintype σ] in
theorem Pdisk_rel (hp : ∀ i, S.RelV (pF i) (pK i)) (r : ℕ) : S.RelV (Pdisk r pF) (Pdisk r pK) :=
  (RelV.list_sum _ fun i _ => hp i).neg

omit [Fintype σ] in
theorem splitMom_rel (hp : ∀ i, S.RelV (pF i) (pK i)) (hP : S.RelV PF PK) (h2 : (2 : K) ≠ 0) (r : ℕ) :
    ∀ i, S.RelV (splitMom r pF PF i) (splitMom r pK PK i) := by
  intro i
  simp only [splitMom]
  split_ifs
  · exact RelV.smul ((Rel.ofNat 2).inv h2) hP
  · exact hp i

end Transfer

end YMEYM.TensorSpecialization281
