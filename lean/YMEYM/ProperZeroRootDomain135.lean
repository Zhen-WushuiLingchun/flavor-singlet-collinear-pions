import YMEYM.DiskAmputatedSine085
import YMEYM.DiskLeadingDuality
import YMEYM.ConservingGramPerturbation

/-!
An explicit nonempty domain for a zero whole-word BG mass with every proper
channel regular.  This is a rational Mandelstam table theorem.  It does not
identify the table with the physical configuration space of component 031.
-/
set_option autoImplicit false

namespace YMEYM.ProperZeroRootDomain135

open DiskPeriodBG DiskLeadingDuality DiskLeadingInsertion DiskAmputatedSine085

/-- The number of unordered edges of a word of length `n`, in `ℚ`. -/
def pairQ (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) - 1) / 2

theorem pairQ_eq_choose (n : ℕ) : pairQ n = (n.choose 2 : ℚ) := by
  exact (Nat.cast_choose_two ℚ n).symm

private theorem pairQ_pos {n : ℕ} (h : 2 ≤ n) : 0 < pairQ n := by
  have hn : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
  unfold pairQ
  have h0 : (0 : ℚ) < (n : ℚ) := by linarith
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  positivity

private theorem pairQ_lt {k m : ℕ} (h2 : 2 ≤ k) (hkm : k < m) :
    pairQ k < pairQ m := by
  have hk : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h2
  have hlt : (k : ℚ) < (m : ℚ) := by exact_mod_cast hkm
  have hp : (0 : ℚ) < ((m : ℚ) - (k : ℚ)) *
      ((m : ℚ) + (k : ℚ) - 1) :=
    mul_pos (by linarith) (by linarith)
  unfold pairQ
  nlinarith

/-- All unordered edges have weight one, except `{a,b}` with weight
`1 - choose(m,2)`. The predicate is symmetric in the endpoints. -/
def edgeTable (a b m i j : ℕ) : ℚ :=
  if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 - pairQ m else 1

private theorem edgeTable_symm (a b m i j : ℕ) :
    edgeTable a b m i j = edgeTable a b m j i := by
  have hp : ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ↔
      ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by tauto
  simp only [edgeTable, hp]

private theorem sp_edgeTable (a b m i j : ℕ) :
    sp (edgeTable a b m) i j = edgeTable a b m i j := by
  unfold sp
  split
  · rfl
  · exact edgeTable_symm a b m j i

private theorem mass_of_all_edges_one (s : ℕ → ℕ → ℚ) (U : List ℕ)
    (h : ∀ x ∈ U, ∀ y ∈ U, sp s x y = 1) :
    sA s U = pairQ U.length := by
  induction U with
  | nil => simp [sA, pairQ]
  | cons x U ih =>
    have ht : ∀ y ∈ U, ∀ z ∈ U, sp s y z = 1 := by
      intro y hy z hz
      exact h y (by simp [hy]) z (by simp [hz])
    have hx : ∀ y ∈ U, sp s x y = 1 := by
      intro y hy
      exact h x (by simp) y (by simp [hy])
    have hs : (U.map (sp s x)).sum = (U.length : ℚ) := by
      calc
        _ = (U.map fun _ => (1 : ℚ)).sum := by
          congr 1
          apply List.map_congr_left
          intro y hy
          exact hx y hy
        _ = _ := by simp
    simp only [sA, hs, ih ht, pairQ, List.length_cons]
    push_cast
    ring

private theorem mass_of_missing_a (a b m : ℕ) (U : List ℕ) (ha : a ∉ U) :
    sA (edgeTable a b m) U = pairQ U.length := by
  apply mass_of_all_edges_one
  intro x hx y hy
  have hxa : x ≠ a := by intro he; exact ha (he ▸ hx)
  have hya : y ≠ a := by intro he; exact ha (he ▸ hy)
  rw [sp_edgeTable]
  simp [edgeTable, hxa, hya]

private theorem mass_of_missing_b (a b m : ℕ) (U : List ℕ) (hb : b ∉ U) :
    sA (edgeTable a b m) U = pairQ U.length := by
  apply mass_of_all_edges_one
  intro x hx y hy
  have hxb : x ≠ b := by intro he; exact hb (he ▸ hx)
  have hyb : y ≠ b := by intro he; exact hb (he ▸ hy)
  rw [sp_edgeTable]
  simp [edgeTable, hxb, hyb]

private theorem mass_of_special_front (a b m : ℕ) (R : List ℕ)
    (hab : a ≠ b) (ha : a ∉ R) (hb : b ∉ R) :
    sA (edgeTable a b m) (a :: b :: R) =
      pairQ (a :: b :: R).length - pairQ m := by
  have hbr : a ∉ b :: R := by simp [hab, ha]
  have htail := mass_of_missing_a a b m (b :: R) hbr
  have hpair : sp (edgeTable a b m) a b = 1 - pairQ m := by
    rw [sp_edgeTable]
    simp [edgeTable]
  have hrest : (R.map (sp (edgeTable a b m) a)).sum = (R.length : ℚ) := by
    calc
      _ = (R.map fun _ => (1 : ℚ)).sum := by
        congr 1
        apply List.map_congr_left
        intro x hx
        have hxb : x ≠ b := by intro he; exact hb (he ▸ hx)
        rw [sp_edgeTable]
        simp [edgeTable, hab, hxb]
      _ = _ := by simp
  calc
    sA (edgeTable a b m) (a :: b :: R) =
        sp (edgeTable a b m) a b +
          (R.map (sp (edgeTable a b m) a)).sum +
          sA (edgeTable a b m) (b :: R) := by
            simp only [sA, List.map_cons, List.sum_cons]
    _ = (1 - pairQ m) + (R.length : ℚ) + pairQ (b :: R).length := by
      rw [hpair, hrest, htail]
    _ = pairQ (a :: b :: R).length - pairQ m := by
      simp only [pairQ, List.length_cons]
      push_cast
      ring

/-- Exact mass formula for every distinct-letter subword. The second branch
is the only place where the distinguished unordered edge occurs. -/
theorem edgeTable_mass (a b m : ℕ) (hab : a ≠ b) (U : List ℕ)
    (hU : U.Nodup) :
    sA (edgeTable a b m) U =
      if a ∈ U ∧ b ∈ U then pairQ U.length - pairQ m else pairQ U.length := by
  by_cases ha : a ∈ U
  · by_cases hb : b ∈ U
    · let R := (U.erase a).erase b
      have hb' : b ∈ U.erase a :=
        (hU.mem_erase_iff).2 ⟨Ne.symm hab, hb⟩
      have hp : U.Perm (a :: b :: R) :=
        (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
      have hUa : a ∉ U.erase a := by
        intro he
        exact (hU.mem_erase_iff.mp he).1 rfl
      have hRa : a ∉ R := by
        intro he
        exact hUa (List.mem_of_mem_erase he)
      have hRb : b ∉ R := by
        intro he
        exact ((hU.erase a).mem_erase_iff.mp he).1 rfl
      have hmass := mass_of_special_front a b m R hab hRa hRb
      rw [if_pos ⟨ha, hb⟩]
      calc
        sA (edgeTable a b m) U = sA (edgeTable a b m) (a :: b :: R) :=
          sA_perm _ hp
        _ = pairQ (a :: b :: R).length - pairQ m := hmass
        _ = pairQ U.length - pairQ m := by rw [← hp.length_eq]
    · rw [if_neg (by simp [hb])]
      exact mass_of_missing_b a b m U hb
  · rw [if_neg (by simp [ha])]
    exact mass_of_missing_a a b m U ha

/-- The same formula expressed with the literal binomial edge count. -/
theorem edgeTable_mass_choose (a b m : ℕ) (hab : a ≠ b) (U : List ℕ)
    (hU : U.Nodup) :
    sA (edgeTable a b m) U =
      if a ∈ U ∧ b ∈ U then
        (U.length.choose 2 : ℚ) - (m.choose 2 : ℚ)
      else (U.length.choose 2 : ℚ) := by
  simpa only [pairQ_eq_choose] using edgeTable_mass a b m hab U hU

/-- Every distinct word of length at least two has a rational table with a
zero whole-word mass and all strictly shorter channels regular. -/
theorem proper_regular_zero_root_exists (B : List ℕ) (hB : B.Nodup)
    (h2 : 2 ≤ B.length) :
    ∃ s : ℕ → ℕ → ℚ, ProperRegular s B ∧ sA s B = 0 := by
  cases B with
  | nil => simp at h2
  | cons a T =>
    cases T with
    | nil => simp at h2
    | cons b T =>
      have hab : a ≠ b := by
        have hnot : a ∉ b :: T := (List.nodup_cons.mp hB).1
        exact fun he => hnot (by simp [he])
      let s := edgeTable a b (a :: b :: T).length
      refine ⟨s, ?_, ?_⟩
      · intro U hU hlt
        intro W hW hW2
        have hWB : W.Sublist (a :: b :: T) := hW.trans hU
        have hWnodup : W.Nodup := hB.sublist hWB
        have hWlt : W.length < (a :: b :: T).length :=
          lt_of_le_of_lt hW.length_le hlt
        have hm := edgeTable_mass a b (a :: b :: T).length hab W hWnodup
        change sA s W ≠ 0
        change sA (edgeTable a b (a :: b :: T).length) W ≠ 0
        rw [hm]
        by_cases hp : a ∈ W ∧ b ∈ W
        · rw [if_pos hp]
          exact sub_ne_zero.mpr (ne_of_lt (pairQ_lt hW2 hWlt))
        · rw [if_neg hp]
          exact ne_of_gt (pairQ_pos hW2)
      · change sA (edgeTable a b (a :: b :: T).length) (a :: b :: T) = 0
        rw [edgeTable_mass a b _ hab (a :: b :: T) hB]
        simp

/-! The same one-edge coefficient has a direct finite-dimensional Gram
realization. The position type is finite and the metric need not be positive;
the parent is an additional null conserved vector. This does not establish
the shift or representative conditions of the physical domain in 031. -/

open ConservingGramPerturbation

def rationalGramMatrix (m : ℕ) (u v : Fin m) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => coefficient (K := ℚ) u v i j / 2

def rationalGram (m : ℕ) (u v : Fin m) :
    LinearMap.BilinForm ℚ (Fin m → ℚ) :=
  Matrix.toBilin' (rationalGramMatrix m u v)

def leg (m : ℕ) (i : Fin m) : Fin m → ℚ := Pi.single i 1

def parent (m : ℕ) : Fin m → ℚ := -(∑ i : Fin m, leg m i)

theorem rationalGram_leg (m : ℕ) (u v i j : Fin m) :
    rationalGram m u v (leg m i) (leg m j) =
      coefficient (K := ℚ) u v i j / 2 := by
  exact Matrix.toBilin'_single _ i j

theorem rationalGram_symmetric (m : ℕ) (u v : Fin m)
    (x y : Fin m → ℚ) :
    rationalGram m u v x y = rationalGram m u v y x := by
  simp only [rationalGram, Matrix.toBilin'_apply, rationalGramMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficient_symmetric u v i j]
  ring

theorem leg_null (m : ℕ) (u v : Fin m) (huv : u ≠ v) (i : Fin m) :
    rationalGram m u v (leg m i) (leg m i) = 0 := by
  rw [rationalGram_leg, coefficient_diagonal u v huv]
  norm_num

theorem momentum_conservation (m : ℕ) :
    (∑ i : Fin m, leg m i) + parent m = 0 := by
  simp [parent]

theorem parent_null (m : ℕ) (u v : Fin m) :
    rationalGram m u v (parent m) (parent m) = 0 := by
  have hsum : rationalGram m u v (parent m) (parent m) =
      ∑ i : Fin m, ∑ j : Fin m, coefficient (K := ℚ) u v i j / 2 := by
    simp [parent, map_sum, LinearMap.sum_apply, rationalGram_leg]
  rw [hsum]
  have hzero : subsetCoefficient (K := ℚ) u v Finset.univ = 0 :=
    subsetCoefficient_univ u v
  calc
    (∑ i : Fin m, ∑ j : Fin m, coefficient (K := ℚ) u v i j / 2) =
        (∑ i : Fin m, ∑ j : Fin m, coefficient (K := ℚ) u v i j) / 2 := by
          simp only [Finset.sum_div]
    _ = 0 := by simpa [subsetCoefficient] using congrArg (· / (2 : ℚ)) hzero

/-- A concrete finite-dimensional null-leg, null-parent, conserved Gram
configuration exists at every multiplicity at least two. -/
theorem rationalGram_configuration_exists (m : ℕ) (hm : 2 ≤ m) :
    ∃ u v : Fin m, u ≠ v ∧
      (∀ i : Fin m, rationalGram m u v (leg m i) (leg m i) = 0) ∧
      (∑ i : Fin m, leg m i) + parent m = 0 ∧
      rationalGram m u v (parent m) (parent m) = 0 := by
  let u : Fin m := ⟨0, by omega⟩
  let v : Fin m := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v]
  exact ⟨u, v, huv, fun i => leg_null m u v huv i,
    momentum_conservation m, parent_null m u v⟩

end YMEYM.ProperZeroRootDomain135
