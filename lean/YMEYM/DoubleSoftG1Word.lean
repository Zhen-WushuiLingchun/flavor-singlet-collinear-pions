import YMEYM.DoubleSoftG1Jets

/-! Positional root partitions and the regular remainder of the double-soft tree. -/

set_option autoImplicit false

namespace PionProjection.DoubleSoft.G1
noncomputable section

open YMEYM CayleyTrees CayleySingleSoft ChiralSoftRegular
open CayleyCollinearInterpolation CayleyCollinearDomain CayleyJetRecursion

variable {α γ : Type*}

private theorem partition_eq_of_lengths {P Q : List (List α)}
    (hword : P.flatten = Q.flatten) (hlen : P.map List.length = Q.map List.length) : P = Q := by
  induction P generalizing Q with
  | nil => cases Q <;> simp_all
  | cons A P ih =>
    cases Q with
    | nil => simp at hlen
    | cons B Q =>
      have ⟨h₁, h₂⟩ := List.cons.inj hlen
      have ⟨h₃, h₄⟩ := List.append_inj hword h₁
      exact congrArg₂ List.cons h₃ (ih h₄ h₂)

def keepPart (n : ℕ) (p : List (List α)) : Prop :=
  p.map List.length ≠ [n-2, 1, 1] ∧ p.map List.length ≠ [1, n-2, 1]

instance (n : ℕ) (p : List (List α)) : Decidable (keepPart n p) := by
  unfold keepPart
  infer_instance

def ordinaryParts (w : List α) : List (List (List α)) :=
  (oddSplits w).filter fun p => decide (keepPart w.length p)

theorem mem_ordinaryParts {w : List α} {p : List (List α)} :
    p ∈ ordinaryParts w ↔ p ∈ oddSplits w ∧ keepPart w.length p := by
  simp [ordinaryParts]

private theorem keepPart_map (f : α → γ) (n : ℕ) (p : List (List α)) :
    keepPart n (p.map (List.map f)) ↔ keepPart n p := by
  simp [keepPart, List.map_map, Function.comp_def]

theorem ordinaryParts_map (f : α → γ) (w : List α) :
    ordinaryParts (w.map f) = (ordinaryParts w).map (List.map (List.map f)) := by
  simp only [ordinaryParts, oddSplits_map, List.length_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp [keepPart_map]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The original root sum with precisely the two maximal end blocks removed. -/
def remainder (B : LinearMap.BilinForm K V) (w : List V) : K :=
  ((ordinaryParts w).map (term B)).sum

theorem root_decomposition (B : LinearMap.BilinForm K V) (l r a : V) (M : List V)
    (hM : 2 ≤ M.length) (heven : M.length % 2 = 0) :
    numer B ((l :: (M ++ [r])) ++ [a]) =
      term B [l :: M, [r], [a]] + term B [[l], M ++ [r], [a]] +
        remainder B ((l :: (M ++ [r])) ++ [a]) := by
  classical
  let w := (l :: (M ++ [r])) ++ [a]
  let L := [l :: M, [r], [a]]
  let R := [[l], M ++ [r], [a]]
  have hlen : w.length - 2 = M.length + 1 := by simp [w]
  have hLs : L.map List.length = [w.length - 2, 1, 1] := by simp [L, hlen]
  have hRs : R.map List.length = [1, w.length - 2, 1] := by simp [R, hlen]
  have hLf : L.flatten = w := by simp [L, w, List.append_assoc]
  have hRf : R.flatten = w := by simp [R, w, List.append_assoc]
  have hmemL : L ∈ oddSplits w := by
    rw [mem_oddSplits_iff]
    simp [L, hLf]
    omega
  have hmemR : R ∈ oddSplits w := by
    rw [mem_oddSplits_iff]
    simp [R, hRf]
    omega
  have hLR : L ≠ R := by
    intro h
    have hh := congrArg (fun z : List (List V) => z.map List.length) h
    rw [hLs, hRs, hlen] at hh
    have hone : M.length + 1 = 1 := (List.cons.inj hh).1
    omega
  have hnd : (L :: R :: ordinaryParts w).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, (nodup_oddSplits w).filter _⟩⟩
    · simp only [List.mem_cons, mem_ordinaryParts, keepPart, hLs, ne_eq, not_true_eq_false,
        false_and, and_false, or_false]
      exact hLR
    · simp [mem_ordinaryParts, keepPart, hRs]
  have hperm : (oddSplits w).Perm (L :: R :: ordinaryParts w) := by
    apply (List.perm_ext_iff_of_nodup (nodup_oddSplits w) hnd).mpr
    intro p
    simp only [List.mem_cons, mem_ordinaryParts]
    constructor
    · intro hp
      by_cases h : keepPart w.length p
      · exact Or.inr (Or.inr ⟨hp, h⟩)
      · simp only [keepPart, not_and_or, not_ne_iff] at h
        rcases h with h | h
        · exact Or.inl (partition_eq_of_lengths ((flatten_of_mem_oddSplits hp).trans hLf.symm)
            (h.trans hLs.symm))
        · exact Or.inr (Or.inl (partition_eq_of_lengths ((flatten_of_mem_oddSplits hp).trans hRf.symm)
            (h.trans hRs.symm)))
    · rintro (rfl | rfl | ⟨hp, _⟩)
      · exact hmemL
      · exact hmemR
      · exact hp
  change numer B w = term B L + term B R + remainder B w
  rw [numer_eq]
  change ((oddSplits w).map (term B)).sum = _
  rw [(hperm.map (term B)).sum_eq]
  simp only [List.map_cons, List.sum_cons, remainder, add_assoc]

section Lifted

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι]
local notation "Vₛ" => ι → PowerSeries K
variable {S : Submodule K (τ → K)}

/-- A hard position with a reference endpoint and a family of first-order coefficients. -/
structure Leaf (S : Submodule K (τ → K)) (ι : Type*) where
  series : τ → ι → PowerSeries K
  reference : ι → PowerSeries K
  jet : ∀ i, FamilyJet S (fun t => inclusion (series t i)) (atZero reference i)

/-- The regular object that vanishes to first order by the Adler comparison. -/
def psi (G : Matrix ι ι K) (l : Vₛ) (M : List Vₛ) (r a : Vₛ) : LaurentSeries K :=
  remainder (metric G) ((hardWord l M r ++ [a]).map lift) +
    numer (metric G) (((l+a) :: M).map lift)

private theorem leaf_map_units (G : Matrix ι ι K) (k : γ → ι → K) (f : α → γ) (w : List α)
    {n : ℕ} (h : IntervalUnits G k (w.map f) n) :
    IntervalUnits G (k ∘ f) w n := by
  intro b hb hb3 hbl hbo
  simpa only [List.map_map, Function.comp_def] using
    h (b.map f) (hb.map f) (by simpa using hb3) (by simpa using hbl) (by simpa using hbo)

/-- Transport the endpoint domain to the regular terms, retaining hard positions. -/
theorem psiFamilyJet (G : Matrix ι ι K) (P : ι → K) (l : Leaf S ι)
    (M : List (Leaf S ι)) (r : Leaf S ι) (a : τ → Vₛ)
    (ha : ∀ i, FamilyJet S (fun t => inclusion (a t i)) 0)
    (D : PositionalDomain G P l.reference (M.map Leaf.reference) r.reference) :
    ∃ C : K, FamilyJet S (fun t => psi G (l.series t) (M.map fun b => b.series t)
      (r.series t) (a t)) C := by
  let ref : Option (Leaf S ι) → Label (K := K) (ι := ι) := Option.map Leaf.reference
  let x : Option (Leaf S ι) → τ → Vₛ := fun b t => b.elim (a t) (fun h => h.series t)
  let w : List (Option (Leaf S ι)) := (l :: (M ++ [r])).map some ++ [none]
  have hx (b : Option (Leaf S ι)) (i : ι) :
      FamilyJet S (fun t => lift (x b t) i) ((endpoint ∘ ref) b i) := by
    cases b with
    | none => exact ha i
    | some b => exact b.jet i
  have hmap : w.map ref = word l.reference (M.map Leaf.reference) r.reference := by
    simp [w, ref, word, hardWord, List.map_map, Function.comp_def]
  have hw (t : τ) : w.map (fun b => lift (x b t)) =
      (hardWord (l.series t) (M.map fun b => b.series t) (r.series t) ++ [a t]).map lift := by
    simp [w, x, hardWord, List.map_map, Function.comp_def]
  have hch := safeRootChannels D
  have hreg (p : List (List (Option (Leaf S ι)))) (hp : p ∈ ordinaryParts w)
      (b : List (Option (Leaf S ι))) (hb : b ∈ p) : IntervalUnits G (endpoint ∘ ref) b b.length := by
    have hpm : (p.map (List.map ref)) ∈ ordinaryParts (word l.reference (M.map Leaf.reference) r.reference) := by
      rw [← hmap, ordinaryParts_map]
      exact List.mem_map_of_mem hp
    obtain ⟨hp₀, hp₁⟩ := mem_ordinaryParts.mp hpm
    have hL : p.map (List.map ref) ≠ leftPartition l.reference (M.map Leaf.reference) r.reference := by
      intro h
      apply hp₁.1
      simp [h, leftPartition, leftWord_length, word_length] <;> omega
    have hR : p.map (List.map ref) ≠ rightPartition l.reference (M.map Leaf.reference) r.reference := by
      intro h
      apply hp₁.2
      simp [h, rightPartition, rightWord_length, word_length] <;> omega
    apply leaf_map_units G endpoint ref b
    simpa only [List.length_map] using
      hch.other _ hp₀ hL hR (b.map ref) (List.mem_map_of_mem hb)
  have hF := termsFamilyJet G (fun b t => lift (x b t)) (endpoint ∘ ref) hx (ordinaryParts w) hreg
  let cF := ((ordinaryParts w).map (fun p =>
    term (Matrix.toBilin' G) (p.map (List.map (endpoint ∘ ref))))).sum
  have hF' : FamilyJet S (fun t => remainder (metric G)
      ((hardWord (l.series t) (M.map fun b => b.series t) (r.series t) ++ [a t]).map lift)) cF := by
    simpa only [remainder, ← hw, ordinaryParts_map, List.map_map, Function.comp_def, cF] using hF
  let v : List (Option (Leaf S ι)) := none :: M.map some
  let y : Option (Leaf S ι) → τ → Vₛ := fun b t => b.elim (l.series t + a t) (fun h => h.series t)
  let ref' : Option (Leaf S ι) → Label (K := K) (ι := ι) :=
    fun b => some (b.elim l.reference Leaf.reference)
  have hyv (b : Option (Leaf S ι)) (i : ι) :
      FamilyJet S (fun t => lift (y b t) i) ((endpoint ∘ ref') b i) := by
    cases b with
    | none => simpa [y, ref', lift, endpoint, map_add] using (l.jet i).add (ha i)
    | some b => exact b.jet i
  have hvmap : v.map ref' = leftWord l.reference (M.map Leaf.reference) := by
    simp [v, ref', leftWord, List.map_map, Function.comp_def]
  have hvreg : IntervalUnits G (endpoint ∘ ref') v (v.length - 2) := by
    apply leaf_map_units G endpoint ref' v
    rw [hvmap]
    have hl := congrArg List.length hvmap
    simp only [List.length_map] at hl
    rw [hl]
    exact hch.left
  have hv := numerFamilyJet G (fun b t => lift (y b t)) (endpoint ∘ ref') hyv v hvreg
  refine ⟨cF + numer (Matrix.toBilin' G) (v.map (endpoint ∘ ref')), ?_⟩
  simpa [psi, v, y, List.map_map, Function.comp_def] using hF'.add hv

end Lifted
end
end PionProjection.DoubleSoft.G1
