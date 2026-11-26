import YMEYM.CayleyCyclicArcSupport20261014
import YMEYM.CayleyCurrentWords20261014
import YMEYM.CayleyDensityContractions20261014
import YMEYM.CayleyEulerCharge20261014
import YMEYM.CayleyFiniteEulerWard20261014
import YMEYM.CayleyTraceWordAdapter20261014
import YMEYM.CayleyWordMatrix20261014
import YMEYM.ProperEulerFourierModes20261014
import YMEYM.TraceOpenEuler20261014
import YMEYM.TraceWordPDeriv20261014
import YMEYM.TwoClosedSecondJetNoether20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CoefficientSubring20261015.lean`.
Original SHA-256 `eb4180df71414d7d94deb4494331bb5d7d5d537819ad4bb0cc5f8479ad81e047`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace YMEYM.CoefficientSubring20261015

open MvPolynomial
open YMEYM.TwoClosedSecondJetNoether20261014
open YMEYM.ProperEulerFourierModes20261014
open YMEYM.TraceWordPDeriv20261014
open YMEYM.TraceOpenEuler20261014
open YMEYM.CayleyWordMatrix20261014
open YMEYM.CayleyCurrentWords20261014
open YMEYM.CayleyTraceWordAdapter20261014
open YMEYM.CayleyEulerCharge20261014
open YMEYM.CayleyFiniteEulerWard20261014

noncomputable section

section Generic

variable {R σ : Type*} [CommRing R]

def testCoeffSubring (A : Subring R) (T : (σ →₀ ℕ) → Prop)
    (hT : ∀ e e', e ≤ e' → T e' → T e) : Subring (MvPolynomial σ R) where
  carrier := {f | ∀ e, T e → f.coeff e ∈ A}
  mul_mem' := by
    intro f k (hf : ∀ e, T e → f.coeff e ∈ A) (hk : ∀ e, T e → k.coeff e ∈ A)
    show ∀ e, T e → (f*k).coeff e ∈ A
    intro e he
    rw [coeff_mul]
    refine A.sum_mem fun x hx => ?_
    have hsum : x.1+x.2=e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    exact A.mul_mem (hf _ (hT _ _ (hsum ▸ le_self_add) he)) (hk _ (hT _ _ (hsum ▸ le_add_self) he))
  one_mem' := by
    show ∀ e, T e → (1 : MvPolynomial σ R).coeff e ∈ A
    intro e _
    rw [coeff_one]
    split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  add_mem' := by
    intro f k (hf : ∀ e, T e → f.coeff e ∈ A) (hk : ∀ e, T e → k.coeff e ∈ A)
    show ∀ e, T e → (f+k).coeff e ∈ A
    intro e he
    have hc : (f+k).coeff e=f.coeff e+k.coeff e := by simp
    rw [hc]
    exact A.add_mem (hf e he) (hk e he)
  zero_mem' := by
    show ∀ e, T e → (0 : MvPolynomial σ R).coeff e ∈ A
    intro e _
    have hc : (0 : MvPolynomial σ R).coeff e=0 := by simp
    rw [hc]
    exact A.zero_mem
  neg_mem' := by
    intro f (hf : ∀ e, T e → f.coeff e ∈ A)
    show ∀ e, T e → (-f).coeff e ∈ A
    intro e he
    rw [coeff_neg]
    exact A.neg_mem (hf e he)

theorem mem_testCoeffSubring (A : Subring R) (T : (σ →₀ ℕ) → Prop)
    (hT : ∀ e e', e ≤ e' → T e' → T e) (f : MvPolynomial σ R) :
    f ∈ testCoeffSubring A T hT ↔ ∀ e, T e → f.coeff e ∈ A := Iff.rfl

def coeffSubring (A : Subring R) : Subring (MvPolynomial σ R) :=
  testCoeffSubring A (fun _ => True) (fun _ _ _ _ => trivial)

theorem mem_coeffSubring (A : Subring R) (f : MvPolynomial σ R) :
    f ∈ coeffSubring A ↔ ∀ e, f.coeff e ∈ A :=
  ⟨fun hf e => hf e trivial, fun hf e _ => hf e⟩

theorem C_mem_test (A : Subring R) (T : (σ →₀ ℕ) → Prop)
    (hT : ∀ e e', e ≤ e' → T e' → T e) {c : R} (hc : c ∈ A) :
    (C c : MvPolynomial σ R) ∈ testCoeffSubring A T hT := by
  rw [mem_testCoeffSubring]
  intro e _
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact A.zero_mem

theorem X_mem_test (A : Subring R) (T : (σ →₀ ℕ) → Prop)
    (hT : ∀ e e', e ≤ e' → T e' → T e) (x : σ) :
    (X x : MvPolynomial σ R) ∈ testCoeffSubring A T hT := by
  rw [mem_testCoeffSubring]
  intro e _
  rw [coeff_X]
  split_ifs
  · exact A.one_mem
  · exact A.zero_mem

theorem eval₂_mem {τ : Type*} (A : Subring R) (S : Subring (MvPolynomial τ R))
    (φ : R →+* MvPolynomial τ R) (v : σ → MvPolynomial τ R)
    (hφ : ∀ c ∈ A, φ c ∈ S) (hv : ∀ x, v x ∈ S)
    {f : MvPolynomial σ R} (hf : f ∈ coeffSubring A) : eval₂ φ v f ∈ S := by
  rw [eval₂_eq]
  refine S.sum_mem fun m _ => S.mul_mem (hφ _ ((mem_coeffSubring A f).1 hf m)) ?_
  exact S.prod_mem fun i _ => S.pow_mem (hv i) _

theorem derivation_mem (A : Subring R) (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (hD : ∀ x, D (X x) ∈ coeffSubring A) {f : MvPolynomial σ R} (hf : f ∈ coeffSubring A) :
    D f ∈ coeffSubring A := by
  let S : Subring (MvPolynomial σ R) :=
    { carrier := {k | k ∈ coeffSubring A ∧ D k ∈ coeffSubring A}
      mul_mem' := by
        intro a b ha hb
        refine ⟨(coeffSubring A).mul_mem ha.1 hb.1, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact (coeffSubring A).add_mem ((coeffSubring A).mul_mem ha.1 hb.2)
          ((coeffSubring A).mul_mem hb.1 ha.2)
      one_mem' := ⟨(coeffSubring A).one_mem, by rw [Derivation.map_one_eq_zero]; exact (coeffSubring A).zero_mem⟩
      add_mem' := by
        intro a b ha hb
        exact ⟨(coeffSubring A).add_mem ha.1 hb.1, by rw [map_add]; exact (coeffSubring A).add_mem ha.2 hb.2⟩
      zero_mem' := ⟨(coeffSubring A).zero_mem, by rw [map_zero]; exact (coeffSubring A).zero_mem⟩
      neg_mem' := by
        intro a ha
        exact ⟨(coeffSubring A).neg_mem ha.1, by rw [map_neg]; exact (coeffSubring A).neg_mem ha.2⟩ }
  have hS : eval₂ C X f ∈ S := by
    refine eval₂_mem A S C X ?_ ?_ hf
    · intro c hc
      exact ⟨C_mem_test A _ _ hc, by rw [MvPolynomial.derivation_C]; exact (coeffSubring A).zero_mem⟩
    · intro x
      exact ⟨X_mem_test A _ _ x, hD x⟩
  rw [eval₂_eta] at hS
  exact hS.2

theorem pderiv_mem (A : Subring R) (i : σ) {f : MvPolynomial σ R} (hf : f ∈ coeffSubring A) :
    pderiv i f ∈ coeffSubring A := by
  refine derivation_mem A (pderiv i) ?_ hf
  intro x
  rw [pderiv_X]
  by_cases hx : x=i
  · subst hx
    rw [Pi.single_eq_same]
    exact (coeffSubring A).one_mem
  · rw [Pi.single_eq_of_ne hx]
    exact (coeffSubring A).zero_mem

end Generic

section Jets

variable {R Sp ι : Type*} [CommRing R]

theorem lowJet_mem (A : Subring R) (x : LowVar Sp ι) :
    lowJet (R := R) x ∈ coeffSubring A := by
  rcases x with a | (⟨a,mu⟩ | ⟨a,mu,nu⟩)
  · exact X_mem_test A _ _ _
  · exact X_mem_test A _ _ _
  · exact X_mem_test A _ _ _

theorem embed_mem (A : Subring R) {f : Low (R := R) (A := Sp) (ι := ι)}
    (hf : f ∈ coeffSubring A) : embed f ∈ coeffSubring A := by
  change aeval lowJet f ∈ coeffSubring A
  rw [aeval_def, algebraMap_eq]
  exact eval₂_mem A _ C lowJet (fun c hc => C_mem_test A _ _ hc) (lowJet_mem A) hf

theorem total_mem (A : Subring R) (mu : ι) {f : Jet (R := R) (A := Sp) (ι := ι)}
    (hf : f ∈ coeffSubring A) : total mu f ∈ coeffSubring A := by
  refine derivation_mem A (total mu) ?_ hf
  rintro ⟨a,I⟩
  rw [total_X]
  exact X_mem_test A _ _ _

variable [Fintype Sp] [Fintype ι]

theorem euler_mem (A : Subring R) (half : R) (hhalf : half ∈ A)
    {L : Low (R := R) (A := Sp) (ι := ι)} (hL : L ∈ coeffSubring A) (a : Sp) :
    euler half L a ∈ coeffSubring A := by
  have hemb (x : LowVar Sp ι) : embed (pderiv x L) ∈ coeffSubring A := embed_mem A (pderiv_mem A x hL)
  unfold euler momentum lphi YMEYM.TwoClosedSecondJetNoether20261014.p q rawQ
  refine (coeffSubring A).sub_mem (hemb _) ((coeffSubring A).sum_mem fun mu _ => ?_)
  refine total_mem A mu ((coeffSubring A).sub_mem (hemb _) ((coeffSubring A).sum_mem fun rho _ => ?_))
  exact total_mem A rho ((coeffSubring A).mul_mem (C_mem_test A _ _ hhalf)
    ((coeffSubring A).add_mem (hemb _) (hemb _)))

end Jets

section Modes

variable {R F ι P : Type*} [CommRing R] [Fintype P]

theorem momentumWeight_mem (A : Subring R) (s : P → R) (hs : ∀ i, s i ∈ A) (d : P →₀ ℕ) :
    momentumWeight s d ∈ A :=
  A.sum_mem fun i _ => A.mul_mem (hs i) (natCast_mem A _)

theorem jetMultiplier_mem (A : Subring R) (omega : ι → P → R) (homega : ∀ mu i, omega mu i ∈ A)
    (I : ι →₀ ℕ) (d : P →₀ ℕ) : jetMultiplier omega I d ∈ A := by
  unfold jetMultiplier Finsupp.prod
  exact A.prod_mem fun mu _ => A.pow_mem (momentumWeight_mem A _ (homega mu) d) _

theorem modeJetValue_mem (A : Subring R) (T : (P →₀ ℕ) → Prop)
    (hT : ∀ e e', e ≤ e' → T e' → T e) (omega : ι → P → R) (homega : ∀ mu i, omega mu i ∈ A)
    (x : F → MvPolynomial P R) (hx : ∀ a e, T e → (x a).coeff e ∈ A) (j : JetVar F ι) :
    modeJetValue omega x j ∈ testCoeffSubring A T hT := by
  rcases j with ⟨a,I⟩
  rw [mem_testCoeffSubring]
  intro e he
  rw [coefficient_modeJetValue]
  exact A.mul_mem (jetMultiplier_mem A omega homega I e) (hx a e he)

theorem modeEvaluation_coeff_mem (A : Subring R) (T : (P →₀ ℕ) → Prop)
    (hT : ∀ e e', e ≤ e' → T e' → T e) (omega : ι → P → R) (homega : ∀ mu i, omega mu i ∈ A)
    (x : F → MvPolynomial P R) (hx : ∀ a e, T e → (x a).coeff e ∈ A)
    {f : Jet (R := R) (A := F) (ι := ι)} (hf : f ∈ coeffSubring A) (e : P →₀ ℕ) (he : T e) :
    (modeEvaluation omega x f).coeff e ∈ A := by
  have hmem : eval₂ C (modeJetValue omega x) f ∈ testCoeffSubring A T hT :=
    eval₂_mem A _ C _ (fun c hc => C_mem_test A _ _ hc)
      (modeJetValue_mem A T hT omega homega x hx) hf
  exact (mem_testCoeffSubring A T hT _).1 hmem e he

end Modes

section Words

variable {R ι : Type*} [CommRing R] [Fintype ι]

def WeightsIn (A : Subring R) (ws : Words R ι) : Prop := ∀ t ∈ ws, t.1 ∈ A

def TensorWeightsIn (A : Subring R) (f : WordTensor R ι) : Prop := ∀ x, WeightsIn A (f x)

variable (A : Subring R)

theorem weights_nil : WeightsIn A ([] : Words R ι) := fun _ ht => absurd ht List.not_mem_nil

theorem weights_append {ws vs : Words R ι} (hw : WeightsIn A ws) (hv : WeightsIn A vs) :
    WeightsIn A (ws++vs) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hw t h
  · exact hv t h

theorem weights_flatMap {β : Type*} (bs : List β) (f : β → Words R ι)
    (hf : ∀ b ∈ bs, WeightsIn A (f b)) : WeightsIn A (bs.flatMap f) := by
  intro t ht
  obtain ⟨b,hb,htb⟩ := List.mem_flatMap.mp ht
  exact hf b hb t htb

theorem weights_scale {r : R} (hr : r ∈ A) {ws : Words R ι} (hw : WeightsIn A ws) :
    WeightsIn A (scaleWords r ws) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact A.mul_mem hr (hw u hu)

theorem weights_product {ws vs : Words R ι} (hw : WeightsIn A ws) (hv : WeightsIn A vs) :
    WeightsIn A (productWords ws vs) := by
  intro t ht
  obtain ⟨u,hu,htu⟩ := List.mem_flatMap.mp ht
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp htu
  exact A.mul_mem (hw u hu) (hv z hz)

theorem tensor_scale {r : R} (hr : r ∈ A) {f : WordTensor R ι} (hf : TensorWeightsIn A f) :
    TensorWeightsIn A (wordScale r f) := fun x => weights_scale A hr (hf x)

theorem tensor_add {f k : WordTensor R ι} (hf : TensorWeightsIn A f) (hk : TensorWeightsIn A k) :
    TensorWeightsIn A (wordAdd f k) := fun x => weights_append A (hf x) (hk x)

theorem tensor_product (r : ℕ) {f k : WordTensor R ι} (hf : TensorWeightsIn A f)
    (hk : TensorWeightsIn A k) : TensorWeightsIn A (wordProduct r f k) :=
  fun x => weights_product A (hf x) (hk _)

theorem tensor_permute {r : ℕ} (p : Fin r ≃ Fin r) {f : WordTensor R ι}
    (hf : TensorWeightsIn A f) : TensorWeightsIn A (wordPermute p f) := fun _ => hf _

theorem tensor_sum {β : Type*} (s : Finset β) (f : β → WordTensor R ι)
    (hf : ∀ b ∈ s, TensorWeightsIn A (f b)) : TensorWeightsIn A (wordSum s f) :=
  fun x => weights_flatMap A _ _ fun b hb => hf b (Finset.mem_toList.mp hb) x

theorem tensor_single {s : List (Slot ι)} : WeightsIn A ([((1 : R),s)] : Words R ι) := by
  intro t ht
  rw [List.mem_singleton] at ht
  subst ht
  exact A.one_mem

theorem tensor_identity : TensorWeightsIn A (identityWords (R := R) (ι := ι)) := fun _ => tensor_single A

theorem tensor_pion : TensorWeightsIn A (pionWords (R := R) (ι := ι)) := fun _ => tensor_single A

theorem tensor_first : TensorWeightsIn A (firstWords (R := R) (ι := ι)) := fun _ => tensor_single A

theorem tensor_second : TensorWeightsIn A (secondWords (R := R) (ι := ι)) := fun _ => tensor_single A

theorem tensor_empty : TensorWeightsIn A (fun _ => ([] : Words R ι)) := fun _ => weights_nil A

theorem tensor_pionPower (n : ℕ) : TensorWeightsIn A (pionPowerWords (R := R) (ι := ι) n) := by
  induction n with
  | zero => exact tensor_identity A
  | succ n ih => exact tensor_product A 0 ih (tensor_pion A)

theorem tensor_powerResponse (n : ℕ) : TensorWeightsIn A (powerResponseWords (R := R) (ι := ι) n) := by
  induction n with
  | zero => exact tensor_empty A
  | succ n ih =>
    exact tensor_add A (tensor_product A 1 ih (tensor_pion A))
      (tensor_product A 0 (tensor_pionPower A n) (tensor_first A))

variable {A}

theorem sign_weight_mem {ii : R} (hii : ii ∈ A) (k l : ℕ) : (-ii)^k*ii^l ∈ A :=
  A.mul_mem (A.pow_mem (A.neg_mem hii) k) (A.pow_mem hii l)

theorem tensor_current {ii : R} (hii : ii ∈ A) (n : ℕ) :
    TensorWeightsIn A (currentWords (ι := ι) ii n) := by
  unfold currentWords
  exact tensor_sum A _ _ fun kl _ => tensor_scale A (sign_weight_mem hii kl.1 kl.2)
    (tensor_product A 1 (tensor_product A 0 (tensor_pionPower A kl.1) (tensor_first A))
      (tensor_pionPower A kl.2))

theorem tensor_fullCurrent {ii : R} (hii : ii ∈ A) (n : ℕ) :
    TensorWeightsIn A (fullCurrentWords (ι := ι) ii n) := by
  cases n with
  | zero => exact tensor_empty A
  | succ n => exact tensor_current hii n

theorem tensor_derivativeCurrent {ii : R} (hii : ii ∈ A) (n : ℕ) :
    TensorWeightsIn A (derivativeCurrentWords (ι := ι) ii n) := by
  cases n with
  | zero => exact tensor_empty A
  | succ n =>
    exact tensor_sum A _ _ fun kl _ => tensor_scale A (sign_weight_mem hii kl.1 kl.2)
      (tensor_add A (tensor_add A
        (tensor_product A 2 (tensor_product A 1 (tensor_powerResponse A kl.1) (tensor_first A))
          (tensor_pionPower A kl.2))
        (tensor_product A 2 (tensor_product A 0 (tensor_pionPower A kl.1) (tensor_second A))
          (tensor_pionPower A kl.2)))
        (tensor_permute A _ (tensor_product A 1 (tensor_product A 0 (tensor_pionPower A kl.1)
          (tensor_first A)) (tensor_powerResponse A kl.2))))

theorem tensor_covariantCurrent {ii : R} (hii : ii ∈ A) (n : ℕ) :
    TensorWeightsIn A (covariantCurrentWords (ι := ι) ii n) := by
  unfold covariantCurrentWords
  refine tensor_add A (tensor_derivativeCurrent hii n) (tensor_scale A hii ?_)
  exact tensor_sum A _ _ fun kl _ => tensor_add A
    (tensor_product A 1 (tensor_fullCurrent hii kl.1) (tensor_fullCurrent hii kl.2))
    (tensor_scale A (A.neg_mem A.one_mem) (tensor_permute A _
      (tensor_product A 1 (tensor_fullCurrent hii kl.1) (tensor_fullCurrent hii kl.2))))

theorem tensor_seriesProduct (r : ℕ) {f k : ℕ → WordTensor R ι}
    (hf : ∀ n, TensorWeightsIn A (f n)) (hk : ∀ n, TensorWeightsIn A (k n)) (n : ℕ) :
    TensorWeightsIn A (wordSeriesProduct r f k n) :=
  tensor_sum A _ _ fun kl _ => tensor_product A r (hf kl.1) (hk kl.2)

theorem tensor_jj {ii : R} (hii : ii ∈ A) (n : ℕ) : TensorWeightsIn A (jjWords (ι := ι) ii n) :=
  tensor_seriesProduct 1 (tensor_fullCurrent hii) (tensor_fullCurrent hii) n

theorem tensor_dd {ii : R} (hii : ii ∈ A) (n : ℕ) : TensorWeightsIn A (ddWords (ι := ι) ii n) :=
  tensor_seriesProduct 2 (tensor_covariantCurrent hii) (tensor_covariantCurrent hii) n

theorem tensor_ddj {ii : R} (hii : ii ∈ A) (n : ℕ) : TensorWeightsIn A (ddjWords (ι := ι) ii n) :=
  tensor_seriesProduct 4 (tensor_dd hii) (tensor_fullCurrent hii) n

theorem tensor_ddjj {ii : R} (hii : ii ∈ A) (n : ℕ) : TensorWeightsIn A (ddjjWords (ι := ι) ii n) :=
  tensor_seriesProduct 5 (tensor_ddj hii) (tensor_fullCurrent hii) n

theorem tensor_jjj {ii : R} (hii : ii ∈ A) (n : ℕ) : TensorWeightsIn A (jjjWords (ι := ι) ii n) :=
  tensor_seriesProduct 2 (tensor_jj hii) (tensor_fullCurrent hii) n

theorem tensor_jjjj {ii : R} (hii : ii ∈ A) (n : ℕ) : TensorWeightsIn A (jjjjWords (ι := ι) ii n) :=
  tensor_seriesProduct 3 (tensor_jjj hii) (tensor_fullCurrent hii) n

theorem tensor_jjjjj {ii : R} (hii : ii ∈ A) (n : ℕ) : TensorWeightsIn A (jjjjjWords (ι := ι) ii n) :=
  tensor_seriesProduct 4 (tensor_jjjj hii) (tensor_fullCurrent hii) n

theorem tensor_sixJ {ii : R} (hii : ii ∈ A) (n : ℕ) : TensorWeightsIn A (sixJWords (ι := ι) ii n) :=
  tensor_seriesProduct 5 (tensor_jjjjj hii) (tensor_fullCurrent hii) n

theorem weights_contracted {β : Type*} (s : Finset β) (weight : β → R) (frame : β → ℕ → ι)
    (words : WordTensor R ι) (hw : ∀ z, weight z ∈ A) (hwords : TensorWeightsIn A words) :
    WeightsIn A (contractedWords s weight frame words) :=
  weights_flatMap A _ _ fun z _ => weights_scale A (hw z) (hwords _)

theorem weights_pair {g : ι → ι → R} (hg : ∀ mu nu, g mu nu ∈ A) {words : WordTensor R ι}
    (hwords : TensorWeightsIn A words) : WeightsIn A (pairTraceWords g words) :=
  weights_contracted _ _ _ _ (fun z => hg z.1 z.2) hwords

theorem weights_six {g : ι → ι → R} (hg : ∀ mu nu, g mu nu ∈ A) (p : Fin 6 ≃ Fin 6)
    {words : WordTensor R ι} (hwords : TensorWeightsIn A words) :
    WeightsIn A (sixTraceWords g p words) := by
  refine weights_contracted _ _ _ _ ?_ hwords
  rintro ⟨mu,alpha,nu,beta,rho,gamma⟩
  exact A.mul_mem (A.mul_mem (hg _ _) (hg _ _)) (hg _ _)

theorem weights_kinetic {g : ι → ι → R} (hg : ∀ mu nu, g mu nu ∈ A) {ii half : R}
    (hii : ii ∈ A) (hhalf : half ∈ A) (n : ℕ) : WeightsIn A (kineticTraceWords g ii half n) :=
  weights_scale A hhalf (weights_pair hg (tensor_jj hii n))

theorem weights_l6 {g : ι → ι → R} (hg : ∀ mu nu, g mu nu ∈ A) {ii third : R}
    (hii : ii ∈ A) (hthird : third ∈ A) (n : ℕ) : WeightsIn A (l6TraceWords g ii third n) := by
  have h4 : (4 : R) ∈ A := ofNat_mem A 4
  have h8 : (8 : R) ∈ A := ofNat_mem A 8
  have hm1 : (-1 : R) ∈ A := A.neg_mem A.one_mem
  unfold l6TraceWords
  refine weights_append A (weights_append A (weights_append A (weights_append A ?_ ?_) ?_) ?_) ?_
  · exact weights_scale A (A.neg_mem (A.mul_mem h4 hthird)) (weights_append A
      (weights_six hg _ (tensor_ddjj hii n)) (weights_scale A hm1 (weights_six hg _ (tensor_ddjj hii n))))
  · exact weights_scale A (A.neg_mem h4) (weights_six hg _ (tensor_sixJ hii n))
  · exact weights_scale A (A.mul_mem h8 hthird) (weights_six hg _ (tensor_sixJ hii n))
  · exact weights_scale A (A.mul_mem h8 hthird) (weights_six hg _ (tensor_sixJ hii n))
  · exact weights_scale A (A.neg_mem (A.mul_mem h4 hthird)) (weights_six hg _ (tensor_sixJ hii n))

theorem weights_interaction {g : ι → ι → R} (hg : ∀ mu nu, g mu nu ∈ A) {ii half third coupling : R}
    (hii : ii ∈ A) (hhalf : half ∈ A) (hthird : third ∈ A) (hc : coupling ∈ A) (cutoff : ℕ) :
    WeightsIn A (interactionTraceWords g ii half third coupling cutoff) := by
  unfold interactionTraceWords
  exact weights_append A (weights_flatMap A _ _ fun n _ => weights_kinetic hg hii hhalf n)
    (weights_scale A hc (weights_flatMap A _ _ fun n _ => weights_l6 hg hii hthird n))

end Words

section Trace

variable {R c ι : Type*} [CommRing R] [Fintype c]

theorem lowProduct_entry_mem (A : Subring R) (ss : List (Slot ι)) (a b : c) :
    lowProduct (R := R) (c := c) ss a b ∈ coeffSubring A := by
  induction ss generalizing a b with
  | nil =>
    change ((1 : Matrix c c (Low (R := R) (A := c×c) (ι := ι))) a b) ∈ coeffSubring A
    rw [Matrix.one_apply]
    split_ifs
    · exact (coeffSubring A).one_mem
    · exact (coeffSubring A).zero_mem
  | cons s ss ih =>
    change ((lowMatrix (R := R) (c := c) s * lowProduct (R := R) (c := c) ss :
      Matrix c c (Low (R := R) (A := c×c) (ι := ι))) a b) ∈ coeffSubring A
    rw [Matrix.mul_apply]
    exact (coeffSubring A).sum_mem fun k _ =>
      (coeffSubring A).mul_mem (by simp only [lowMatrix, Matrix.of_apply]; exact X_mem_test A _ _ _) (ih k b)

theorem finiteTraceDensity_mem (A : Subring R) (terms : List (R×List (Slot ι)))
    (hw : ∀ t ∈ terms, t.1 ∈ A) : finiteTraceDensity (c := c) terms ∈ coeffSubring A := by
  unfold finiteTraceDensity
  refine (coeffSubring A).list_sum_mem fun f hf => ?_
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  unfold traceDensity
  refine (coeffSubring A).mul_mem (C_mem_test A _ _ (hw t ht)) ?_
  unfold Matrix.trace Matrix.diag
  exact (coeffSubring A).sum_mem fun i _ => lowProduct_entry_mem A t.2 i i

end Trace

section Interaction

variable {R ι : Type*} [CommRing R] [Fintype ι] {h : ℕ}

theorem finiteCayleyInteraction_mem (A : Subring R) (g : ι → ι → R) (hg : ∀ mu nu, g mu nu ∈ A)
    (ii half third coupling : R) (hii : ii ∈ A) (hhalf : half ∈ A) (hthird : third ∈ A)
    (hc : coupling ∈ A) (cutoff : ℕ) :
    finiteCayleyInteraction (c := Fin h) g ii half third coupling cutoff ∈ coeffSubring A := by
  rw [actual_Cayley_interaction_trace_words]
  exact finiteTraceDensity_mem A _ (weights_interaction hg hii hhalf hthird hc cutoff)

end Interaction

end

end YMEYM.CoefficientSubring20261015

