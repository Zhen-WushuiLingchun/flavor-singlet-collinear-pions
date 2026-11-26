import YMEYM.ActualVectorCutSewing

/-!
# Linearity of the actual 275 BG recursion in a unique external label

No Ward, factorization, or regularity conclusion is assumed. Each literal
binary/ternary split contains the unique label in exactly one child.
The final maps are bundled linear maps with the actual current/numerator
as their `toFun`. Repeated labels are deliberately excluded.
-/

set_option autoImplicit false

namespace YMEYM.ActualVectorNodeLinear

open Matrix TensorGenerators275 TensorSpecialization281 ActualVectorCutLocal ActualVectorCutSewing

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

theorem bin_add_left (G : Matrix σ σ K) (a a' b pa pb : σ → K) :
    bin G (a + a') b pa pb = bin G a b pa pb + bin G a' b pa pb := by
  ext i
  simp only [bin, dot_add_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem bin_add_right (G : Matrix σ σ K) (a b b' pa pb : σ → K) :
    bin G a (b + b') pa pb = bin G a b pa pb + bin G a b' pa pb := by
  ext i
  simp only [bin, dot_add_left, dot_add_right,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tri_add_left (G : Matrix σ σ K) (a a' b c : σ → K) :
    tri G (a + a') b c = tri G a b c + tri G a' b c := by
  ext i
  simp only [tri, dot_add_left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tri_add_middle (G : Matrix σ σ K) (a b b' c : σ → K) :
    tri G a (b + b') c = tri G a b c + tri G a b' c := by
  ext i
  simp only [tri, dot_add_left, dot_add_right,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem tri_add_right (G : Matrix σ σ K) (a b c c' : σ → K) :
    tri G a b (c + c') = tri G a b c + tri G a b c' := by
  ext i
  simp only [tri, dot_add_right, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype σ] in
theorem linear_comp {f g : (σ → K) → σ → K}
    (hf : IsLinearMap K f) (hg : IsLinearMap K g) :
    IsLinearMap K (fun v => f (g v)) where
  map_add u v := by rw [hg.map_add, hf.map_add]
  map_smul c u := by rw [hg.map_smul, hf.map_smul]

omit [Fintype σ] in
theorem linear_add {f g : (σ → K) → σ → K}
    (hf : IsLinearMap K f) (hg : IsLinearMap K g) :
    IsLinearMap K (fun v => f v + g v) where
  map_add u v := by rw [hf.map_add, hg.map_add]; abel
  map_smul c u := by rw [hf.map_smul, hg.map_smul, smul_add]

omit [Fintype σ] in
theorem linear_smul (c : K) {f : (σ → K) → σ → K} (hf : IsLinearMap K f) :
    IsLinearMap K (fun v => c • f v) where
  map_add u v := by rw [hf.map_add, smul_add]
  map_smul d u := by rw [hf.map_smul, smul_comm c d]

omit [Fintype σ] in
theorem linear_list_sum {τ : Type*} (xs : List τ) (f : τ → (σ → K) → σ → K)
    (hf : ∀ x ∈ xs, IsLinearMap K (f x)) :
    IsLinearMap K (fun v => (xs.map (fun x => f x v)).sum) := by
  induction xs with
  | nil => exact ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons] using
      linear_add (hf x (by simp)) (ih (fun y hy => hf y (by simp [hy])))

theorem bin_left_linear (G : Matrix σ σ K) (b pa pb : σ → K) :
    IsLinearMap K (fun a => bin G a b pa pb) :=
  ⟨fun a a' => bin_add_left G a a' b pa pb,
    fun c a => bin_smul_left G c a b pa pb⟩

theorem bin_right_linear (G : Matrix σ σ K) (a pa pb : σ → K) :
    IsLinearMap K (fun b => bin G a b pa pb) :=
  ⟨fun b b' => bin_add_right G a b b' pa pb,
    fun c b => bin_smul_right G c a b pa pb⟩

theorem tri_left_linear (G : Matrix σ σ K) (b c : σ → K) :
    IsLinearMap K (fun a => tri G a b c) :=
  ⟨fun a a' => tri_add_left G a a' b c, fun d a => tri_smul_left G d a b c⟩

theorem tri_middle_linear (G : Matrix σ σ K) (a c : σ → K) :
    IsLinearMap K (fun b => tri G a b c) :=
  ⟨fun b b' => tri_add_middle G a b b' c, fun d b => tri_smul_middle G d a b c⟩

theorem tri_right_linear (G : Matrix σ σ K) (a b : σ → K) :
    IsLinearMap K (fun c => tri G a b c) :=
  ⟨fun c c' => tri_add_right G a b c c', fun d c => tri_smul_right G d a b c⟩

/-- A structural one-step lemma. Its child linearity/independence inputs
are discharged by actual `currentFuel` induction below. -/
theorem numerWith_node_linear (G : Matrix σ σ K) (p : Nat → σ → K)
    (J : (σ → K) → List Nat → σ → K) {node : Nat} {w : List Nat}
    (hc : w.count node = 1)
    (hl : ∀ u, u <:+: w → u.count node = 1 → IsLinearMap K (fun v => J v u))
    (hz : ∀ u, u <:+: w → node ∉ u → ∀ v, J v u = J 0 u) :
    IsLinearMap K (fun v => numerWith G p (J v) w) := by
  have hb : IsLinearMap K (fun v => ((splits2 w).map (fun xy =>
      bin G (J v xy.1) (J v xy.2) (mom p xy.1) (mom p xy.2))).sum) := by
    apply linear_list_sum
    intro xy hxy
    obtain ⟨ix, iy⟩ := infix_of_mem_splits2 hxy
    have hcnt : xy.1.count node + xy.2.count node = 1 := by
      rw [← List.count_append, (mem_splits2.mp hxy).1, hc]
    by_cases hx : node ∈ xy.1
    · have hpos := List.count_pos_iff.mpr hx
      have hy : node ∉ xy.2 := by intro hm; have := List.count_pos_iff.mpr hm; omega
      have hcx : xy.1.count node = 1 := by omega
      simpa only [hz _ iy hy] using
        linear_comp (bin_left_linear G (J 0 xy.2) (mom p xy.1) (mom p xy.2)) (hl _ ix hcx)
    · have hzx := List.count_eq_zero.mpr hx
      have hcy : xy.2.count node = 1 := by omega
      simpa only [hz _ ix hx] using
        linear_comp (bin_right_linear G (J 0 xy.1) (mom p xy.1) (mom p xy.2)) (hl _ iy hcy)
  have ht : IsLinearMap K (fun v => ((splits3 w).map (fun xyz =>
      tri G (J v xyz.1) (J v xyz.2.1) (J v xyz.2.2))).sum) := by
    apply linear_list_sum
    intro xyz hxyz
    obtain ⟨ix, iy, iz⟩ := infix_of_mem_splits3 hxyz
    have hcnt : xyz.1.count node + xyz.2.1.count node + xyz.2.2.count node = 1 := by
      rw [← List.count_append, ← List.count_append, (mem_splits3.mp hxyz).1, hc]
    by_cases hx : node ∈ xyz.1
    · have hpos := List.count_pos_iff.mpr hx
      have hy : node ∉ xyz.2.1 := by intro hm; have := List.count_pos_iff.mpr hm; omega
      have hz' : node ∉ xyz.2.2 := by intro hm; have := List.count_pos_iff.mpr hm; omega
      have hcx : xyz.1.count node = 1 := by omega
      simpa only [hz _ iy hy, hz _ iz hz'] using
        linear_comp (tri_left_linear G (J 0 xyz.2.1) (J 0 xyz.2.2)) (hl _ ix hcx)
    · have hzx := List.count_eq_zero.mpr hx
      by_cases hy : node ∈ xyz.2.1
      · have hpos := List.count_pos_iff.mpr hy
        have hz' : node ∉ xyz.2.2 := by intro hm; have := List.count_pos_iff.mpr hm; omega
        have hcy : xyz.2.1.count node = 1 := by omega
        simpa only [hz _ ix hx, hz _ iz hz'] using
          linear_comp (tri_middle_linear G (J 0 xyz.1) (J 0 xyz.2.2)) (hl _ iy hcy)
      · have hzy := List.count_eq_zero.mpr hy
        have hcz : xyz.2.2.count node = 1 := by omega
        simpa only [hz _ ix hx, hz _ iy hy] using
          linear_comp (tri_right_linear G (J 0 xyz.1) (J 0 xyz.2.1)) (hl _ iz hcz)
  exact linear_add hb ht

theorem currentFuel_node_independent (G : Matrix σ σ K) (p e : Nat → σ → K)
    (n : Nat) {node : Nat} {w : List Nat} (hn : node ∉ w) (u v : σ → K) :
    currentFuel G p (Function.update e node u) n w =
      currentFuel G p (Function.update e node v) n w := by
  apply currentFuel_congr_on_word
  · intro i _; rfl
  · intro i hi
    have hin : i ≠ node := by intro h; subst i; exact hn hi
    rw [Function.update_of_ne hin, Function.update_of_ne hin]

/-- Exact linearity for the actual finite-fuel recursion, at every fuel.
No invertibility is used: the result is algebraic in the chosen external
polarization. Cut/residue theorems keep their separate regular domains. -/
theorem currentFuel_node_linear (G : Matrix σ σ K) (p e : Nat → σ → K)
    (n : Nat) {node : Nat} {w : List Nat} (hc : w.count node = 1) :
    IsLinearMap K (fun v => currentFuel G p (Function.update e node v) n w) := by
  induction n generalizing w with
  | zero => exact ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
  | succ n ih =>
    by_cases hlen : w.length = 1
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hin : i = node :=
        (List.mem_singleton.mp (List.count_pos_iff.mp (show 0 < [i].count node by omega))).symm
      subst i
      simp only [currentFuel, List.length_cons, List.length_nil, Nat.zero_add,
        ite_eq_left, List.headD_cons, Function.update_self]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · have hnum := numerWith_node_linear G p
          (fun v => currentFuel G p (Function.update e node v) n) hc
          (fun u _ hcu => ih hcu)
          (fun u _ hnu v => currentFuel_node_independent G p e n hnu v 0)
      simpa only [currentFuel, ite_eq_right hlen] using
        linear_smul (dot G (mom p w) (mom p w))⁻¹ hnum

theorem current_node_linear (G : Matrix σ σ K) (p e : Nat → σ → K)
    {node : Nat} {w : List Nat} (hc : w.count node = 1) :
    IsLinearMap K (fun v => current G p (Function.update e node v) w) :=
  currentFuel_node_linear G p e w.length hc

theorem current_node_independent (G : Matrix σ σ K) (p e : Nat → σ → K)
    {node : Nat} {w : List Nat} (hn : node ∉ w) (u v : σ → K) :
    current G p (Function.update e node u) w =
      current G p (Function.update e node v) w :=
  currentFuel_node_independent G p e w.length hn u v

theorem numer_node_linear (G : Matrix σ σ K) (p e : Nat → σ → K)
    {node : Nat} {w : List Nat} (hc : w.count node = 1) :
    IsLinearMap K (fun v => numer G p (Function.update e node v) w) :=
  numerWith_node_linear G p (fun v => current G p (Function.update e node v)) hc
    (fun _ _ hcu => current_node_linear G p e hcu)
    (fun _ _ hnu v => current_node_independent G p e hnu v 0)

/-- Bundled actual current map; its function is not an auxiliary generator. -/
def currentNodeMap (G : Matrix σ σ K) (p e : Nat → σ → K)
    (node : Nat) (w : List Nat) (hd : w.Nodup) (hn : node ∈ w) :
    (σ → K) →ₗ[K] (σ → K) :=
  IsLinearMap.mk' _ (current_node_linear G p e (List.count_eq_one_of_mem hd hn))

/-- Bundled actual amputated numerator map; no root mass is inverted here. -/
def numerNodeMap (G : Matrix σ σ K) (p e : Nat → σ → K)
    (node : Nat) (w : List Nat) (hd : w.Nodup) (hn : node ∈ w) :
    (σ → K) →ₗ[K] (σ → K) :=
  IsLinearMap.mk' _ (numer_node_linear G p e (List.count_eq_one_of_mem hd hn))

theorem currentNodeMap_apply (G : Matrix σ σ K) (p e : Nat → σ → K)
    (node : Nat) (w : List Nat) (hd : w.Nodup) (hn : node ∈ w) (v : σ → K) :
    currentNodeMap G p e node w hd hn v = current G p (Function.update e node v) w := rfl

theorem numerNodeMap_apply (G : Matrix σ σ K) (p e : Nat → σ → K)
    (node : Nat) (w : List Nat) (hd : w.Nodup) (hn : node ∈ w) (v : σ → K) :
    numerNodeMap G p e node w hd hn v = numer G p (Function.update e node v) w := rfl

/-- The actual rooted YM amplitude is a linear functional of any unique
node in its numerator word. The last leg is a different label. -/
def ymNodeFunctional (G : Matrix σ σ K) (p e : Nat → σ → K)
    (node k : Nat) (w : List Nat) (hd : w.Nodup) (hn : node ∈ w) (hk : k ≠ node) :
    (σ → K) →ₗ[K] K where
  toFun v := ymAmp G p (Function.update e node v) (w ++ [k])
  map_add' u v := by
    simp only [ymAmp, List.dropLast_concat, List.getLastD_concat, Function.update_of_ne hk]
    rw [(numer_node_linear G p e (List.count_eq_one_of_mem hd hn)).map_add, dot_add_left]
  map_smul' c u := by
    simp only [ymAmp, List.dropLast_concat, List.getLastD_concat, Function.update_of_ne hk]
    rw [(numer_node_linear G p e (List.count_eq_one_of_mem hd hn)).map_smul, dot_smul_left]
    rfl

theorem ymNodeFunctional_apply (G : Matrix σ σ K) (p e : Nat → σ → K)
    (node k : Nat) (w : List Nat) (hd : w.Nodup) (hn : node ∈ w) (hk : k ≠ node)
    (v : σ → K) :
    ymNodeFunctional G p e node k w hd hn hk v =
      ymAmp G p (Function.update e node v) (w ++ [k]) := rfl

end
end YMEYM.ActualVectorNodeLinear
