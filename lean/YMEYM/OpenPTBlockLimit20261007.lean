import YMEYM.OpenDenBlockContraction20261005
import YMEYM.HamiltonBlockDecomposition20261007

/-! Limits of the actual directed openPT under affine collision. Both finite
boundary factors remain present; their nonvanishing is derived locally. -/
namespace YMEYM.OpenPTBlockLimit20261007

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
open YMEYM.WorldsheetPTBoundary20261005
open YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetGaugeChain20261005
open YMEYM.OpenDenBlockContraction20261005
open YMEYM.HamiltonBlockDecomposition20261007

variable {β A : Type*} {ℓ : Filter β}

theorem tendsto_chainTail_map (a : β → ℂ) (a0 : ℂ)
    (x : β → A → ℂ) (x0 : A → ℂ) (L : List A)
    (ha : Tendsto a ℓ (𝓝 a0)) (hx : ∀ j, Tendsto (fun p => x p j) ℓ (𝓝 (x0 j))) :
    Tendsto (fun p => chainTail (a p) (L.map (x p))) ℓ (𝓝 (chainTail a0 (L.map x0))) := by
  induction L generalizing a a0 with
  | nil => simpa only [List.map_nil, chainTail] using
      (tendsto_const_nhds : Tendsto (fun _ : β => (1 : ℂ)) ℓ (𝓝 1))
  | cons b B ih =>
    simpa only [List.map_cons, chainTail] using
      (ha.sub (hx b)).mul (ih (fun p => x p b) (x0 b) (hx b))

theorem tendsto_openDen_map (x : β → A → ℂ) (x0 : A → ℂ) (L : List A)
    (hx : ∀ j, Tendsto (fun p => x p j) ℓ (𝓝 (x0 j))) :
    Tendsto (fun p => openDen (L.map (x p))) ℓ (𝓝 (openDen (L.map x0))) := by
  cases L with
  | nil => simpa only [List.map_nil, openDen] using
      (tendsto_const_nhds : Tendsto (fun _ : β => (1 : ℂ)) ℓ (𝓝 1))
  | cons b B => simpa only [List.map_cons, openDen] using
      tendsto_chainTail_map (fun p => x p b) (x0 b) x x0 B (hx b) hx

theorem tendsto_openDen_append_node (x : β → A → ℂ) (x0 : A → ℂ) (pre : List A)
    (z : β → ℂ) (z0 : ℂ) (hz : Tendsto z ℓ (𝓝 z0))
    (hx : ∀ j, Tendsto (fun p => x p j) ℓ (𝓝 (x0 j))) :
    Tendsto (fun p => openDen (pre.map (x p) ++ [z p])) ℓ
      (𝓝 (openDen (pre.map x0 ++ [z0]))) := by
  cases pre with
  | nil => simpa [openDen, chainTail] using
      (tendsto_const_nhds : Tendsto (fun _ : β => (1 : ℂ)) ℓ (𝓝 1))
  | cons b B =>
    have hh := (tendsto_chainTail_map (fun p => x p b) (x0 b) x x0 B (hx b) hx).mul
      ((hx (lastAt b B)).sub hz)
    simpa only [List.map_cons, List.cons_append, openDen, chainTail_split,
      chainTail, lastAt_map, mul_one] using hh

def collisionWord (epsilon c : ℂ) (x u : A → ℂ)
    (pre : List A) (b : A) (B post : List A) : List ℂ :=
  pre.map x ++ clusteredBlock epsilon c ((b :: B).map u) ++ post.map x

def collisionRegularDen (epsilon c : ℂ) (x u : A → ℂ)
    (pre : List A) (b : A) (B post : List A) : ℂ :=
  regularBlockDen epsilon c (pre.map x) (u b) (B.map u) (post.map x)

theorem collisionWord_denominator (epsilon c : ℂ) (x u : A → ℂ)
    (pre : List A) (b : A) (B post : List A) :
    openDen (collisionWord epsilon c x u pre b B post) =
      epsilon ^ B.length * collisionRegularDen epsilon c x u pre b B post := by
  simpa only [collisionWord, collisionRegularDen, List.map_cons, List.length_map] using
    openDen_clustered_block epsilon c (pre.map x) (u b) (B.map u) (post.map x)

theorem collisionRegularDen_zero (c : ℂ) (x u : A → ℂ)
    (pre : List A) (b : A) (B post : List A) :
    collisionRegularDen 0 c x u pre b B post =
      openDen ((b :: B).map u) * openDen (pre.map x ++ [c] ++ post.map x) := by
  simpa only [collisionRegularDen, List.map_cons] using
    regularBlockDen_zero c (pre.map x) (u b) (B.map u) (post.map x)

theorem tendsto_collisionRegularDen
    (epsilon c : β → ℂ) (c0 : ℂ) (x u : β → A → ℂ) (x0 u0 : A → ℂ)
    (pre : List A) (b : A) (B post : List A)
    (he : Tendsto epsilon ℓ (𝓝 0)) (hc : Tendsto c ℓ (𝓝 c0))
    (hx : ∀ j, Tendsto (fun p => x p j) ℓ (𝓝 (x0 j)))
    (hu : ∀ j, Tendsto (fun p => u p j) ℓ (𝓝 (u0 j))) :
    Tendsto (fun p => collisionRegularDen (epsilon p) (c p) (x p) (u p) pre b B post) ℓ
      (𝓝 (openDen ((b :: B).map u0) * openDen (pre.map x0 ++ [c0] ++ post.map x0))) := by
  have hfirst : Tendsto (fun p => c p + epsilon p * u p b) ℓ (𝓝 c0) := by
    simpa using hc.add (he.mul (hu b))
  have hlast : Tendsto (fun p => c p + epsilon p * u p (lastAt b B)) ℓ (𝓝 c0) := by
    simpa using hc.add (he.mul (hu (lastAt b B)))
  have hp := tendsto_openDen_append_node x x0 pre
    (fun p => c p + epsilon p * u p b) c0 hfirst hx
  have hi := tendsto_openDen_map u u0 (b :: B) hu
  have ht := tendsto_chainTail_map (fun p => c p + epsilon p * u p (lastAt b B))
    c0 x x0 post hlast hx
  have hh := (hp.mul hi).mul ht
  have hnode : openDen (pre.map x0 ++ [c0] ++ post.map x0) =
      openDen (pre.map x0 ++ [c0]) * chainTail c0 (post.map x0) := by
    simpa only [List.append_assoc, List.singleton_append] using
      openDen_through_node (pre.map x0) (post.map x0) c0
  rw [hnode]
  convert hh using 1
  · funext p
    simp only [collisionRegularDen, regularBlockDen, List.map_cons, lastAt_map]
  · congr 1
    ring

/-- Local legality follows from the two surviving literal denominators. -/
theorem collision_denominators_eventually_ne_zero
    (epsilon c : β → ℂ) (c0 : ℂ) (x u : β → A → ℂ) (x0 u0 : A → ℂ)
    (pre : List A) (b : A) (B post : List A)
    (he : Tendsto epsilon ℓ (𝓝 0)) (hc : Tendsto c ℓ (𝓝 c0))
    (hx : ∀ j, Tendsto (fun p => x p j) ℓ (𝓝 (x0 j)))
    (hu : ∀ j, Tendsto (fun p => u p j) ℓ (𝓝 (u0 j)))
    (hen : ∀ᶠ p in ℓ, epsilon p ≠ 0)
    (hi : openDen ((b :: B).map u0) ≠ 0)
    (ho : openDen (pre.map x0 ++ [c0] ++ post.map x0) ≠ 0) :
    ∀ᶠ p in ℓ,
      collisionRegularDen (epsilon p) (c p) (x p) (u p) pre b B post ≠ 0 ∧
      openDen (collisionWord (epsilon p) (c p) (x p) (u p) pre b B post) ≠ 0 := by
  have hr := (tendsto_collisionRegularDen epsilon c c0 x u x0 u0 pre b B post he hc hx hu).eventually_ne
    (mul_ne_zero hi ho)
  filter_upwards [hr, hen] with p hp hep
  refine ⟨hp, ?_⟩
  rw [collisionWord_denominator]
  exact mul_ne_zero (pow_ne_zero _ hep) hp

theorem tendsto_scaled_collision_openPT
    (epsilon c : β → ℂ) (c0 : ℂ) (x u : β → A → ℂ) (x0 u0 : A → ℂ)
    (pre : List A) (b : A) (B post : List A)
    (he : Tendsto epsilon ℓ (𝓝 0)) (hc : Tendsto c ℓ (𝓝 c0))
    (hx : ∀ j, Tendsto (fun p => x p j) ℓ (𝓝 (x0 j)))
    (hu : ∀ j, Tendsto (fun p => u p j) ℓ (𝓝 (u0 j)))
    (hen : ∀ᶠ p in ℓ, epsilon p ≠ 0)
    (hi : openDen ((b :: B).map u0) ≠ 0)
    (ho : openDen (pre.map x0 ++ [c0] ++ post.map x0) ≠ 0) :
    Tendsto (fun p => epsilon p ^ B.length *
      openPT (collisionWord (epsilon p) (c p) (x p) (u p) pre b B post)) ℓ
      (𝓝 (openPT ((b :: B).map u0) * openPT (pre.map x0 ++ [c0] ++ post.map x0))) := by
  have hr := tendsto_collisionRegularDen epsilon c c0 x u x0 u0 pre b B post he hc hx hu
  have hh := hr.inv₀ (mul_ne_zero hi ho)
  have hn := collision_denominators_eventually_ne_zero
    epsilon c c0 x u x0 u0 pre b B post he hc hx hu hen hi ho
  have hv : (openDen ((b :: B).map u0) * openDen (pre.map x0 ++ [c0] ++ post.map x0))⁻¹ =
      openPT ((b :: B).map u0) * openPT (pre.map x0 ++ [c0] ++ post.map x0) := by
    simp only [openPT, mul_inv_rev, mul_comm]
  rw [hv] at hh
  apply hh.congr'
  filter_upwards [hen, hn] with p hep hp
  have hf : epsilon p ^ B.length *
      openPT (collisionWord (epsilon p) (c p) (x p) (u p) pre b B post) =
        (collisionRegularDen (epsilon p) (c p) (x p) (u p) pre b B post)⁻¹ := by
    simpa only [collisionWord, collisionRegularDen, List.map_cons, List.length_map] using
      (scaled_openPT_clustered_block (epsilon p) (c p) (pre.map (x p))
        (u p b) (B.map (u p)) (post.map (x p)) hep hp.1).2
  exact hf.symm

def hamiltonCollisionWord [DecidableEq A] {n : ℕ} (Q : Fin (n + 1) → A) (V : Finset A)
    (epsilon c : ℂ) (x u : A → ℂ) : List ℂ :=
  List.ofFn (fun j => if Q j ∈ V then c + epsilon * u (Q j) else x (Q j))

theorem hamiltonCollisionWord_eq_collisionWord [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi)
    (epsilon c : ℂ) (x u : A → ℂ) :
    hamiltonCollisionWord Q V epsilon c x u =
      collisionWord epsilon c x u (intervalPrefix Q lo) (Q lo)
        (intervalTail Q lo hi hlohi) (intervalPostfix Q hi) := by
  let z := fun a => if a ∈ V then c + epsilon * u a else x a
  have hp : (intervalPrefix Q lo).map z = (intervalPrefix Q lo).map x := by
    apply List.map_congr_left
    intro a ha
    exact ite_eq_right (intervalPrefix_not_mem Q V lo hi hmem a ha)
  have ht : (intervalPostfix Q hi).map z = (intervalPostfix Q hi).map x := by
    apply List.map_congr_left
    intro a ha
    exact ite_eq_right (intervalPostfix_not_mem Q V lo hi hmem a ha)
  have hb : (intervalBlock Q lo hi hlohi).map z =
      clusteredBlock epsilon c ((intervalBlock Q lo hi hlohi).map u) := by
    simp only [clusteredBlock, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro a ha
    obtain ⟨j, hjlo, hjhi, hja⟩ := (mem_intervalBlock_iff Q lo hi hlohi a).mp ha
    have haV : a ∈ V := hja ▸ (hmem j).mpr ⟨hjlo, hjhi⟩
    exact ite_eq_left haV
  change List.ofFn (fun j => z (Q j)) = _
  rw [ofFn_coordinate_decomposition Q z lo hi hlohi, hp, hb, ht, intervalBlock_cons_tail]
  rfl

theorem hamilton_openDen_collision [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (V : Finset A) (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi)
    (epsilon c : ℂ) (x u : A → ℂ) :
    openDen (hamiltonCollisionWord Q V epsilon c x u) =
      epsilon ^ intervalWidth lo hi *
        collisionRegularDen epsilon c x u (intervalPrefix Q lo) (Q lo)
          (intervalTail Q lo hi hlohi) (intervalPostfix Q hi) := by
  rw [hamiltonCollisionWord_eq_collisionWord Q V lo hi hlohi hmem,
    collisionWord_denominator, intervalTail_length]

/-- The exponent is V.card - 1 for the same literal Hamilton list and point set. -/
theorem tendsto_hamilton_scaled_openPT [DecidableEq A] {n : ℕ}
    (Q : Fin (n + 1) → A) (hQ : Function.Injective Q) (V : Finset A)
    (lo hi : Fin (n + 1)) (hlohi : lo ≤ hi)
    (hmem : ∀ j, Q j ∈ V ↔ lo ≤ j ∧ j ≤ hi)
    (hcover : ∀ a ∈ V, ∃ j, Q j = a)
    (epsilon c : β → ℂ) (c0 : ℂ) (x u : β → A → ℂ) (x0 u0 : A → ℂ)
    (he : Tendsto epsilon ℓ (𝓝 0)) (hc : Tendsto c ℓ (𝓝 c0))
    (hx : ∀ j, Tendsto (fun p => x p j) ℓ (𝓝 (x0 j)))
    (hu : ∀ j, Tendsto (fun p => u p j) ℓ (𝓝 (u0 j)))
    (hen : ∀ᶠ p in ℓ, epsilon p ≠ 0)
    (hi0 : openDen ((intervalBlock Q lo hi hlohi).map u0) ≠ 0)
    (ho0 : openDen ((intervalPrefix Q lo).map x0 ++ [c0] ++
      (intervalPostfix Q hi).map x0) ≠ 0) :
    Tendsto (fun p => epsilon p ^ (V.card - 1) *
      openPT (hamiltonCollisionWord Q V (epsilon p) (c p) (x p) (u p))) ℓ
      (𝓝 (openPT ((intervalBlock Q lo hi hlohi).map u0) *
        openPT ((intervalPrefix Q lo).map x0 ++ [c0] ++ (intervalPostfix Q hi).map x0))) := by
  have hi1 : openDen (((Q lo) :: intervalTail Q lo hi hlohi).map u0) ≠ 0 := by
    simpa only [intervalBlock_cons_tail] using hi0
  have hh := tendsto_scaled_collision_openPT epsilon c c0 x u x0 u0
    (intervalPrefix Q lo) (Q lo) (intervalTail Q lo hi hlohi) (intervalPostfix Q hi)
    he hc hx hu hen hi1 ho0
  rw [intervalTail_length, intervalWidth_eq_card_sub_one Q hQ V lo hi hlohi hmem hcover] at hh
  simp_rw [← hamiltonCollisionWord_eq_collisionWord Q V lo hi hlohi hmem] at hh
  simpa only [intervalBlock_cons_tail] using hh
end
end YMEYM.OpenPTBlockLimit20261007