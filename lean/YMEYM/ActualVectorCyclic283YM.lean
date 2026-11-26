import YMEYM.ActualVectorCyclic283F4
import YMEYM.TensorWardYM282Gauge

/-!
Actual all-word Yang-Mills rerooting.  The genuine 282 master Lorenz identity
at total momentum zero is a pairing-flux identity.  Interior deconcatenations
cancel by the actual current recursion and equal complementary masses; the
two singleton endpoints are exactly the two amputated 275 amplitudes.
No rooted-tree, cyclic-amplitude, BCJ or target-Theorem-2 hypothesis is used.
-/
set_option autoImplicit false

namespace YMEYM.ActualVectorCyclic283

open TensorGenerators275 TensorWardYM282

theorem splits2_append_singleton (u : List ℕ) (z : ℕ) (hu : u ≠ []) :
    splits2 (u ++ [z]) =
      (splits2 u).map (fun xy => (xy.1, xy.2 ++ [z])) ++ [(u, [z])] := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a v ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      rw [List.cons_append, splits2_cons a (by simp), splits2_cons a (by simp),
        ih (by simp)]
      simp only [List.map_cons, List.map_append, List.map_map, List.map_nil,
        List.cons_append, Function.comp_def]

theorem sum2_append_singleton {A : Type*} [AddCommGroup A]
    (u : List ℕ) (z : ℕ) (hu : u ≠ []) (f : List ℕ → List ℕ → A) :
    sum2 (u ++ [z]) f = sum2 u (fun x y => f x (y ++ [z])) + f u [z] := by
  unfold sum2
  rw [splits2_append_singleton u z hu]
  simp only [List.map_append, List.sum_append, List.map_map,
    List.map_singleton, List.sum_singleton, Function.comp_def]

theorem sum2_endpoints {A : Type*} [AddCommGroup A]
    (a z : ℕ) (u : List ℕ) (hu : u ≠ []) (f : List ℕ → List ℕ → A) :
    sum2 (a :: u ++ [z]) f =
      f [a] (u ++ [z]) + sum2 u (fun x y => f (a :: x) (y ++ [z])) + f (a :: u) [z] := by
  rw [List.cons_append, sum2_cons a (by simp), sum2_append_singleton u z hu]
  exact (add_assoc _ _ _).symm

section YangMills

variable {K σ : Type*} [Field K] [Fintype σ]

theorem complementary_masses (G : Matrix σ σ K) (p : ℕ → σ → K)
    {x y W : List ℕ} (hxy : x ++ y = W) (hP : mom p W = 0) :
    dot G (mom p x) (mom p x) = dot G (mom p y) (mom p y) := by
  have hs : mom p x + mom p y = 0 := by rw [← mom_append, hxy, hP]
  have hy : mom p y = -mom p x := by
    funext i
    have hi := congrFun hs i
    change mom p x i + mom p y i = 0 at hi
    change mom p y i = -(mom p x i)
    linear_combination hi
  rw [hy, dot_neg_left, dot_neg_right, neg_neg]

/-- Actual Lorenz condition on every nonempty proper linear block.  The
amputated root mass is never required to be nonzero. -/
theorem proper_current_lorenz {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (W : List ℕ)
    (hk : ∀ i ∈ W, dot G (p i) (p i) = 0)
    (he : ∀ i ∈ W, dot G (p i) (e i) = 0)
    (hreg : ∀ v : List ℕ, v <:+: W → 2 ≤ v.length → v.length + 2 ≤ W.length →
      dot G (mom p v) (mom p v) ≠ 0)
    (v : List ℕ) (hv : v <:+: W) (hne : v ≠ []) (hlt : v.length < W.length) :
    dot G (mom p v) (current G p e v) = 0 := by
  apply dot_mom_current_eq_zero hG p e hne
  · exact fun i hi => hk i (hv.subset hi)
  · exact fun i hi => he i (hv.subset hi)
  · intro t htv ht2 htvlen
    exact hreg t (htv.trans hv) ht2 (by omega)

/-- The literal master identity becomes zero total pairing flux at conserved
total momentum, using only the proved current Lorenz law. -/
theorem numer_pairing_flux_zero {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (W : List ℕ)
    (hk : ∀ i ∈ W, dot G (p i) (p i) = 0)
    (he : ∀ i ∈ W, dot G (p i) (e i) = 0) (hP : mom p W = 0)
    (hreg : ∀ v : List ℕ, v <:+: W → 2 ≤ v.length → v.length + 2 ≤ W.length →
      dot G (mom p v) (mom p v) ≠ 0) :
    (sum2 W fun x y => dot G (current G p e x) (numer G p e y) -
      dot G (current G p e y) (numer G p e x)) = 0 := by
  let J := current G p e
  have hL := proper_current_lorenz hG p e W hk he hreg
  have hmaster := dot_mom_numerWith p hG J W
  have h2 : (sum2 W fun x y =>
      dot G (J y) (dot G (mom p x) (mom p x) • J x - numerWith G p J x)
        - dot G (J x) (dot G (mom p y) (mom p y) • J y - numerWith G p J y)
        + 2 * dot G (J x) (mom p y) * dot G (mom p y) (J y)
        - 2 * dot G (J y) (mom p x) * dot G (mom p x) (J x)) =
      sum2 W (fun x y => dot G (J x) (numerWith G p J y) -
        dot G (J y) (numerWith G p J x)) := by
    apply sum2_congr
    intro x y hxy hx hy
    obtain ⟨⟨hxw, hxl⟩, ⟨hyw, hyl⟩⟩ := split2_facts hxy hx hy
    have hlx := hL x hxw hx hxl
    have hly := hL y hyw hy hyl
    change dot G (mom p x) (J x) = 0 at hlx
    change dot G (mom p y) (J y) = 0 at hly
    rw [hlx, hly, dot_sub_right, dot_sub_right, dot_smul_right, dot_smul_right,
      complementary_masses G p hxy hP, dot_comm hG (J y) (J x)]
    ring
  have h3 : (sum3 W fun a b c =>
      -(dot G (J a) (J b) * dot G (mom p c) (J c))
        - dot G (J b) (J c) * dot G (mom p a) (J a)
        + 2 * dot G (J a) (J c) * dot G (mom p b) (J b)) = 0 := by
    rw [← sum3_zero (u := W)]
    apply sum3_congr
    intro a b c habc ha hb hc
    obtain ⟨⟨haw, hal⟩, ⟨hbw, hbl⟩, ⟨hcw, hcl⟩⟩ := split3_facts habc ha hb hc
    have hla := hL a haw ha hal
    have hlb := hL b hbw hb hbl
    have hlc := hL c hcw hc hcl
    change dot G (mom p a) (J a) = 0 at hla
    change dot G (mom p b) (J b) = 0 at hlb
    change dot G (mom p c) (J c) = 0 at hlc
    rw [hla, hlb, hlc]
    ring
  rw [hP, dot_zero_left, h2, h3, add_zero] at hmaster
  exact hmaster.symm

/-- Adjacent rerooting as the two ends of the genuine deconcatenation flux.
The middle may have repeated labels: positions, not label injectivity, index
the actual splitting sums. -/
theorem ymAmp_reroot_ends {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (a z : ℕ) (u : List ℕ) (hu : u ≠ [])
    (hk : ∀ i ∈ a :: u ++ [z], dot G (p i) (p i) = 0)
    (he : ∀ i ∈ a :: u ++ [z], dot G (p i) (e i) = 0)
    (hP : mom p (a :: u ++ [z]) = 0)
    (hreg : ∀ v : List ℕ, v <:+: (a :: u ++ [z]) → 2 ≤ v.length →
      v.length + 2 ≤ (a :: u ++ [z]).length → dot G (mom p v) (mom p v) ≠ 0) :
    ymAmp G p e ((a :: u ++ [z]).rotate 1) = ymAmp G p e (a :: u ++ [z]) := by
  let W := a :: u ++ [z]
  let f := fun x y => dot G (current G p e x) (numer G p e y) -
    dot G (current G p e y) (numer G p e x)
  have hflux : sum2 W f = 0 := numer_pairing_flux_zero hG p e W hk he hP hreg
  have hi : sum2 u (fun x y => f (a :: x) (y ++ [z])) = 0 := by
    rw [← sum2_zero (u := u)]
    apply sum2_congr
    intro x y hxy hx hy
    have hs : (a :: x) ++ (y ++ [z]) = W := by
      dsimp [W]
      simpa only [List.cons_append, List.append_assoc] using
        congrArg (fun t : List ℕ => a :: (t ++ [z])) hxy
    have hxn : a :: x ≠ [] := by simp
    have hyn : y ++ [z] ≠ [] := by simp
    obtain ⟨⟨hxw, _⟩, ⟨hyw, _⟩⟩ := split2_facts hs hxn hyn
    have hxpos := List.length_pos_of_ne_nil hx
    have hypos := List.length_pos_of_ne_nil hy
    have hlen : (a :: x).length + (y ++ [z]).length = W.length := by
      have hslen := congrArg List.length hs
      simp only [List.length_cons, List.length_append] at hslen ⊢
      omega
    have hx2 : 2 ≤ (a :: x).length := by
      simp only [List.length_cons]
      omega
    have hy2 : 2 ≤ (y ++ [z]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hdx := hreg (a :: x) hxw hx2 (by change _ ≤ W.length; omega)
    have hdy := hreg (y ++ [z]) hyw hy2 (by change _ ≤ W.length; omega)
    have hnx := mul_current_of_two_le G p e hx2 hdx
    have hny := mul_current_of_two_le G p e hy2 hdy
    dsimp [f]
    rw [← hnx, ← hny, dot_smul_right, dot_smul_right,
      complementary_masses G p hs hP,
      dot_comm hG (current G p e (y ++ [z])) (current G p e (a :: x))]
    ring
  change sum2 (a :: u ++ [z]) f = 0 at hflux
  rw [sum2_endpoints a z u hu, hi, add_zero] at hflux
  have hfirst : f [a] (u ++ [z]) = ymAmp G p e ((u ++ [z]) ++ [a]) := by
    dsimp [f]
    rw [current_singleton, numer_singleton, dot_zero_right, sub_zero,
      dot_comm hG, ymAmp_append_singleton]
  have hlast : f (a :: u) [z] = -ymAmp G p e ((a :: u) ++ [z]) := by
    rw [ymAmp_append_singleton]
    dsimp [f]
    rw [current_singleton, numer_singleton, dot_zero_right, zero_sub,
      dot_comm hG]
  rw [hfirst, hlast] at hflux
  have heq := sub_eq_zero.mp (show
    ymAmp G p e ((u ++ [z]) ++ [a]) - ymAmp G p e ((a :: u) ++ [z]) = 0 by
      simpa only [sub_eq_add_neg] using hflux)
  rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero]
  exact heq

/-- The actual empty numerator, needed only for the literal zero-, one- and
two-letter definitions. -/
theorem numer_empty (G : Matrix σ σ K) (p e : ℕ → σ → K) :
    numer G p e [] = 0 := by
  simp [numer, numerWith, splits2_nil, splits3_nil]

theorem ymAmp_short (G : Matrix σ σ K) (p e : ℕ → σ → K)
    (W : List ℕ) (h : W.length ≤ 2) : ymAmp G p e W = 0 := by
  cases W with
  | nil => simp only [ymAmp_eq, List.dropLast_nil, numer_empty, dot_zero_left]
  | cons a v =>
    cases v with
    | nil =>
      exact (ymAmp_append_singleton G p e [] a).trans (by rw [numer_empty, dot_zero_left])
    | cons b u =>
      cases u with
      | nil =>
        exact (ymAmp_append_singleton G p e [a] b).trans
          (by rw [numer_singleton, dot_zero_left])
      | cons c u => simp only [List.length_cons] at h; omega

/-- A single adjacent reroot only needs proper linear subchannels, of size
2 through N-2.  No length N-1 or whole-root inverse is requested. -/
theorem ymAmp_rotate_one_linear {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (W : List ℕ)
    (hk : ∀ i ∈ W, dot G (p i) (p i) = 0)
    (he : ∀ i ∈ W, dot G (p i) (e i) = 0) (hP : mom p W = 0)
    (hreg : ∀ v : List ℕ, v <:+: W → 2 ≤ v.length → v.length + 2 ≤ W.length →
      dot G (mom p v) (mom p v) ≠ 0) :
    ymAmp G p e (W.rotate 1) = ymAmp G p e W := by
  by_cases hn : W.length ≤ 2
  · rw [ymAmp_short G p e (W.rotate 1) (by simpa only [List.length_rotate] using hn),
      ymAmp_short G p e W hn]
  · cases W with
    | nil => simp only [List.length_nil] at hn; omega
    | cons a v =>
      induction v using List.reverseRecOn with
      | nil => simp only [List.length_cons, List.length_nil] at hn; omega
      | append_singleton u z _ =>
        have hu : u ≠ [] := by
          intro h
          subst u
          simp only [List.nil_append, List.length_cons, List.length_nil] at hn
          omega
        simpa only [List.cons_append] using
          ymAmp_reroot_ends hG p e a z u hu hk he hP hreg

/-- The requested actual all-word cyclic-domain headline.  Cyclic intervals
are positional infixes of rotations.  Only lengths 2 through N-2 carry
propagator exclusions; on shell, lengths 1 and N-1 are null. -/
theorem ymAmp_rotate_one {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (W : List ℕ)
    (hk : ∀ i ∈ W, dot G (p i) (p i) = 0)
    (he : ∀ i ∈ W, dot G (p i) (e i) = 0) (hP : mom p W = 0)
    (hreg : ∀ (n : ℕ) (v : List ℕ), v <:+: W.rotate n →
      2 ≤ v.length → v.length + 2 ≤ W.length → dot G (mom p v) (mom p v) ≠ 0) :
    ymAmp G p e (W.rotate 1) = ymAmp G p e W := by
  apply ymAmp_rotate_one_linear hG p e W hk he hP
  intro v hv hv2 hvlen
  exact hreg 0 v (by simpa only [List.rotate_zero] using hv) hv2 hvlen

omit [Fintype σ] in
theorem mom_rotate (p : ℕ → σ → K) (W : List ℕ) (n : ℕ) :
    mom p (W.rotate n) = mom p W := by
  unfold mom
  exact ((List.rotate_perm W n).map p).sum_eq

/-- Every cyclic reroot of the actual amputated YM amplitude.  The domain
is transported rather than assumed separately at each induction step. -/
theorem ymAmp_rotate {G : Matrix σ σ K} (hG : G.IsSymm)
    (p e : ℕ → σ → K) (W : List ℕ)
    (hk : ∀ i ∈ W, dot G (p i) (p i) = 0)
    (he : ∀ i ∈ W, dot G (p i) (e i) = 0) (hP : mom p W = 0)
    (hreg : ∀ (k : ℕ) (v : List ℕ), v <:+: W.rotate k →
      2 ≤ v.length → v.length + 2 ≤ W.length → dot G (mom p v) (mom p v) ≠ 0)
    (n : ℕ) : ymAmp G p e (W.rotate n) = ymAmp G p e W := by
  induction n with
  | zero => simp only [List.rotate_zero]
  | succ n ih =>
    have hkn : ∀ i ∈ W.rotate n, dot G (p i) (p i) = 0 :=
      fun i hi => hk i (List.mem_rotate.mp hi)
    have hen : ∀ i ∈ W.rotate n, dot G (p i) (e i) = 0 :=
      fun i hi => he i (List.mem_rotate.mp hi)
    have hPn : mom p (W.rotate n) = 0 := (mom_rotate p W n).trans hP
    have hregn : ∀ (k : ℕ) (v : List ℕ), v <:+: (W.rotate n).rotate k →
        2 ≤ v.length → v.length + 2 ≤ (W.rotate n).length →
        dot G (mom p v) (mom p v) ≠ 0 := by
      intro k v hv hv2 hvlen
      exact hreg (n + k) v (by simpa only [List.rotate_rotate] using hv) hv2
        (by simpa only [List.length_rotate] using hvlen)
    have h := ymAmp_rotate_one hG p e (W.rotate n) hkn hen hPn hregn
    rw [List.rotate_rotate] at h
    exact h.trans ih

end YangMills

end YMEYM.ActualVectorCyclic283
