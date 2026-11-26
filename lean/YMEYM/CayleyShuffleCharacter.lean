/-
# The shuffle character of the actual Cayley current

The parity-twisted character is derived from the recursion and its equation of
motion. The regularity condition below is an explicit sufficient open domain:
every submultiset with at least two positions has nonzero total norm. It is
stronger than the propagator conditions needed to evaluate an individual word.
No character identity, Ward identity, or cross-term cancellation is assumed.
-/
import YMEYM.CayleyShuffleReverse
import Mathlib.Data.List.Perm.Subperm

set_option autoImplicit false

namespace YMEYM.CayleyShuffleCharacter

open YMEYM.CayleyTrees YMEYM.CayleySingleSoft YMEYM.CayleyRowIdentity
  YMEYM.DiskKernelRows YMEYM.CayleyShuffleSplits YMEYM.CayleyShuffleReverse

section Sums
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

def shSum (f : List V → K) (a b : List V) : K :=
  ((shuffles a b).map f).sum

theorem total_shuffle {a b w : List V} (hw : w ∈ shuffles a b) :
    total w = total (a ++ b) := (perm_of_mem_shuffles a b w hw).sum_eq

omit [AddCommGroup V] in
theorem length_shuffle {a b w : List V} (hw : w ∈ shuffles a b) :
    w.length = (a ++ b).length := (perm_of_mem_shuffles a b w hw).length_eq

theorem sum_shPair (f : List V → K) (a₁ a₂ b₁ b₂ : List V) :
    shPair (fun c d => (eps K c d * ((-1 : K)^c.length * f c) * f d) • total d)
      a₁ a₂ b₁ b₂
    = (eps K (a₁ ++ b₁) (a₂ ++ b₂) * (-1 : K)^(a₁.length + b₁.length)
        * shSum f a₁ b₁ * shSum f a₂ b₂) • total (a₂ ++ b₂) := by
  unfold shPair
  have hp : ∀ c ∈ shuffles a₁ b₁, ∀ d ∈ shuffles a₂ b₂,
      (eps K c d * ((-1 : K)^c.length * f c) * f d) • total d
      = (eps K (a₁ ++ b₁) (a₂ ++ b₂) * (-1 : K)^(a₁.length + b₁.length)
          * f c * f d) • total (a₂ ++ b₂) := by
    intro c hc d hd
    rw [eps_of_length K (length_shuffle hc) (length_shuffle hd),
      length_shuffle hc, List.length_append, total_shuffle hd]
    congr 1
    ring
  have hs : ∀ c ∈ shuffles a₁ b₁,
      ((shuffles a₂ b₂).map fun d =>
        (eps K c d * ((-1 : K)^c.length * f c) * f d) • total d).sum
      = ((shuffles a₂ b₂).map fun d =>
        (eps K (a₁ ++ b₁) (a₂ ++ b₂) * (-1 : K)^(a₁.length + b₁.length)
          * f c * f d) • total (a₂ ++ b₂)).sum := by
    intro c hc
    exact congrArg List.sum (List.map_congr_left (hp c hc))
  rw [List.map_congr_left hs]
  exact double_sum_smul (shuffles a₁ b₁) (shuffles a₂ b₂) f f
    (eps K (a₁ ++ b₁) (a₂ ++ b₂) * (-1 : K)^(a₁.length + b₁.length)) (total (a₂ ++ b₂))

end Sums

section Domain
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- Sufficient generic channel domain, retaining positional multiplicities. -/
def SubwordReg (w : List V) : Prop :=
  ∀ c : List V, List.Subperm c w → 2 ≤ c.length → prop B c ≠ 0

theorem SubwordReg.mono {w c : List V} (h : SubwordReg B w) (hc : List.Subperm c w) :
    SubwordReg B c := fun d hd h2 => h d (hd.trans hc) h2

theorem SubwordReg.oddReg {w : List V} (h : SubwordReg B w) : OddReg B w := by
  intro c hc _ h3
  exact h c hc.sublist.subperm (by omega)

theorem SubwordReg.shuffle {a b w : List V} (h : SubwordReg B (a ++ b))
    (hw : w ∈ shuffles a b) : SubwordReg B w :=
  h.mono B (perm_of_mem_shuffles a b w hw).subperm

end Domain

section Factorization
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

noncomputable def cutCoeff (a b : List V) : K := eps K a b * ubar B a * u B b

theorem double_sum_vector {ι κ : Type*} (l : List ι) (m : List κ)
    (f : ι → K) (g : κ → K) (A : ι → V) (D : κ → V) (e : K) :
    (l.map fun i => (m.map fun j => (e * f i * g j) • (A i + D j)).sum).sum
    = (e * (m.map g).sum) • (l.map fun i => f i • A i).sum
      + (e * (l.map f).sum) • (m.map fun j => g j • D j).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hm : (m.map fun j => (e * f i * g j) • (A i + D j)).sum
        = (e * f i * (m.map g).sum) • A i
          + (e * f i) • (m.map fun j => g j • D j).sum := by
      clear ih
      induction m with
      | nil => simp
      | cons j m ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        simp only [smul_add, mul_add, add_smul]
        module
    rw [hm]
    simp only [mul_add, add_smul, smul_add, smul_smul]
    module

theorem ideal_cut_sum (a b : List V) (ha : a ≠ []) (hb : b ≠ []) :
    ((cuts a).map fun ac => ((cuts b).map fun bc =>
      (eps K a b * cutCoeff B ac.1 ac.2 * cutCoeff B bc.1 bc.2)
        • total (ac.2 ++ bc.2)).sum).sum = 0 := by
  simp only [total, List.sum_append]
  rw [double_sum_vector]
  change (eps K a b * conv B b) • lvec B a +
    (eps K a b * conv B a) • lvec B b = 0
  rw [conv_of_ne_nil B ha, conv_of_ne_nil B hb]
  simp

theorem ideal_coefficient (a₁ a₂ b₁ b₂ : List V) :
    eps K (a₁ ++ b₁) (a₂ ++ b₂) * (-1 : K)^(a₁.length + b₁.length)
      * (eps K a₁ b₁ * u B a₁ * u B b₁) * (eps K a₂ b₂ * u B a₂ * u B b₂)
    = eps K (a₁ ++ a₂) (b₁ ++ b₂) * cutCoeff B a₁ a₂ * cutCoeff B b₁ b₂ := by
  unfold cutCoeff ubar
  rw [pow_add]
  have he := eps_cocycle K a₁ a₂ b₁ b₂
  calc
    _ = (eps K (a₁ ++ b₁) (a₂ ++ b₂) * eps K a₁ b₁ * eps K a₂ b₂) *
      ((-1 : K)^a₁.length * (-1 : K)^b₁.length * u B a₁ * u B b₁ * u B a₂ * u B b₂) := by ring
    _ = _ := by rw [he]; ring

end Factorization

section Defect
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

omit [AddCommGroup V] in
theorem cut_prefix_subperm {a : List V} {ac : List V × List V} (h : ac ∈ cuts a) :
    List.Subperm ac.1 a := by
  rw [← mem_cuts.mp h]
  exact (List.prefix_append _ _).sublist.subperm

omit [AddCommGroup V] in
theorem cut_suffix_subperm {a : List V} {ac : List V × List V} (h : ac ∈ cuts a) :
    List.Subperm ac.2 a := by
  rw [← mem_cuts.mp h]
  exact (List.suffix_append _ _).sublist.subperm

/-- Cut factorization isolates the only term not governed by shorter shuffles.
Its coefficient is exactly the character defect, rather than a new assumption. -/
theorem shuffle_lvec_defect (a b : List V) (ha : a ≠ []) (hb : b ≠ [])
    (hsmall : ∀ c d : List V, List.Subperm c a → List.Subperm d b →
      c.length + d.length < a.length + b.length →
      shSum (u B) c d = eps K c d * u B c * u B d) :
    ((shuffles a b).map (lvec B)).sum =
      (shSum (u B) a b - eps K a b * u B a * u B b) • total (a ++ b) := by
  let δ := shSum (u B) a b - eps K a b * u B a * u B b
  let F := fun c d : List V => cutCoeff B c d • total d
  change lhsSum F a b = δ • total (a ++ b)
  rw [lhsSum_eq_rhsSum, rhsSum]
  have point : ∀ ac ∈ cuts a, ∀ bc ∈ cuts b,
      shPair F ac.1 ac.2 bc.1 bc.2 =
      (eps K a b * cutCoeff B ac.1 ac.2 * cutCoeff B bc.1 bc.2)
        • total (ac.2 ++ bc.2) +
      (if ac.1 = [] then if bc.1 = [] then δ • total (a ++ b) else 0 else 0) := by
    intro ac hac bc hbc
    have hea := mem_cuts.mp hac
    have heb := mem_cuts.mp hbc
    have hla : ac.1.length + ac.2.length = a.length := by
      simpa only [List.length_append] using congrArg List.length hea
    have hlb : bc.1.length + bc.2.length = b.length := by
      simpa only [List.length_append] using congrArg List.length heb
    change shPair (fun c d =>
      (eps K c d * ((-1 : K)^c.length * u B c) * u B d) • total d) _ _ _ _ = _
    rw [sum_shPair]
    by_cases hpa : ac.1 = []
    · by_cases hpb : bc.1 = []
      · have hsa : ac.2 = a := by simpa [hpa] using hea
        have hsb : bc.2 = b := by simpa [hpb] using heb
        simp only [hpa, hpb, hsa, hsb, if_true, List.nil_append, List.length_nil,
          pow_zero, eps_nil_left, one_mul, shSum, shuffles_nil_left,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, u_nil]
        dsimp [cutCoeff, ubar, δ, shSum]
        simp only [eps_nil_left, pow_zero, u_nil, one_mul]
        module
      · rw [if_pos hpa, if_neg hpb, add_zero]
        by_cases hz : ac.2 = [] ∧ bc.2 = []
        · simp [hz.1, hz.2, total]
        · rw [hsmall ac.1 bc.1 (cut_prefix_subperm hac) (cut_prefix_subperm hbc)
                (by have := List.length_pos_of_ne_nil (show ac.2 ++ bc.2 ≠ [] by simpa using hz); simp only [List.length_append] at this; omega),
              hsmall ac.2 bc.2 (cut_suffix_subperm hac) (cut_suffix_subperm hbc)
                (by have := List.length_pos_of_ne_nil hpb; omega),
              ideal_coefficient, hea, heb]
    · rw [if_neg hpa, add_zero]
      by_cases hz : ac.2 = [] ∧ bc.2 = []
      · simp [hz.1, hz.2, total]
      · rw [hsmall ac.1 bc.1 (cut_prefix_subperm hac) (cut_prefix_subperm hbc)
              (by have := List.length_pos_of_ne_nil (show ac.2 ++ bc.2 ≠ [] by simpa using hz); simp only [List.length_append] at this; omega),
            hsmall ac.2 bc.2 (cut_suffix_subperm hac) (cut_suffix_subperm hbc)
              (by have := List.length_pos_of_ne_nil hpa; omega),
            ideal_coefficient, hea, heb]
  have inner : ∀ ac ∈ cuts a, innerSum F ac.1 ac.2 b =
      ((cuts b).map fun bc => (eps K a b * cutCoeff B ac.1 ac.2 * cutCoeff B bc.1 bc.2)
        • total (ac.2 ++ bc.2)).sum +
      (if ac.1 = [] then δ • total (a ++ b) else 0) := by
    intro ac hac
    rw [innerSum, List.map_congr_left (point ac hac), sum_map_add]
    congr 1
    by_cases h : ac.1 = []
    · simp only [h, if_true]
      exact sum_cuts_ite_nil_left b (fun _ => δ • total (a ++ b))
    · simp [h]
  rw [List.map_congr_left inner, sum_map_add, ideal_cut_sum B a b ha hb,
    sum_cuts_ite_nil_left a (fun _ => δ • total (a ++ b)), zero_add]

end Defect

section Character
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

/-- The actual Cayley coefficients form a parity-twisted shuffle character.
The proof uses their already-derived equation of motion and shorter words. -/
theorem shuffle_character (hsymm : ∀ v w, B v w = B w v) (a b : List V)
    (hnull : ∀ x ∈ a ++ b, B x x = 0) (hreg : SubwordReg B (a ++ b)) :
    shSum (u B) a b = eps K a b * u B a * u B b := by
  suffices all : ∀ n : ℕ, ∀ a b : List V, a.length + b.length = n →
      (∀ x ∈ a ++ b, B x x = 0) → SubwordReg B (a ++ b) →
      shSum (u B) a b = eps K a b * u B a * u B b from
    all _ a b rfl hnull hreg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hn hnull hreg
    by_cases ha : a = []
    · subst a; simp [shSum, eps_nil_left, u_nil]
    by_cases hb : b = []
    · subst b; simp [shSum, eps_nil_right, u_nil]
    have hsmall : ∀ c d : List V, List.Subperm c a → List.Subperm d b →
        c.length + d.length < a.length + b.length →
        shSum (u B) c d = eps K c d * u B c * u B d := by
      intro c d hc hd hlt
      have hsub := hc.append hd
      exact ih _ (by omega) c d rfl (fun x hx => hnull x (hsub.subset hx))
        (hreg.mono B hsub)
    have hdef := shuffle_lvec_defect B a b ha hb hsmall
    have hE : B (total (a ++ b)) (((shuffles a b).map (lvec B)).sum) = 0 := by
      rw [B_sum_right]
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      rw [← total_shuffle hw]
      exact B_total_lvec B hsymm
        (fun x hx => hnull x ((perm_of_mem_shuffles a b w hw).subset hx))
        ((hreg.shuffle B hw).oddReg B)
    rw [hdef, map_smul, smul_eq_mul] at hE
    have hp : B (total (a ++ b)) (total (a ++ b)) ≠ 0 :=
      hreg (a ++ b) (List.Subperm.refl _) (by
        have hla := List.length_pos_of_ne_nil ha
        have hlb := List.length_pos_of_ne_nil hb
        simp only [List.length_append]
        omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hE).resolve_right hp)

/-- The associated Maurer--Cartan coefficient is primitive for nonempty shuffles. -/
theorem shuffle_primitive (hsymm : ∀ v w, B v w = B w v) (a b : List V)
    (ha : a ≠ []) (hb : b ≠ [])
    (hnull : ∀ x ∈ a ++ b, B x x = 0) (hreg : SubwordReg B (a ++ b)) :
    ((shuffles a b).map (lvec B)).sum = 0 := by
  have hsmall : ∀ c d : List V, List.Subperm c a → List.Subperm d b →
      c.length + d.length < a.length + b.length →
      shSum (u B) c d = eps K c d * u B c * u B d := by
    intro c d hc hd _
    exact shuffle_character B hsymm c d
      (fun x hx => hnull x ((hc.append hd).subset hx)) (hreg.mono B (hc.append hd))
  rw [shuffle_lvec_defect B a b ha hb hsmall,
    shuffle_character B hsymm a b hnull hreg, sub_self, zero_smul]

end Character

end YMEYM.CayleyShuffleCharacter
