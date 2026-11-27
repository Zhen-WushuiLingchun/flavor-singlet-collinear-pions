import YMEYM.TensorGenerators275
import YMEYM.TensorSpecialization281Rel
import YMEYM.ActualVectorCutLocal

set_option autoImplicit false

namespace PionProjection.Contact
noncomputable section

open YMEYM TensorGenerators275 ActualVectorCutLocal
open scoped BigOperators

variable {K σ : Type*} [Field K] [Fintype σ]

def entriesIn (R : Subring K) (v : σ → K) : Prop := ∀ a, v a ∈ R

private theorem entriesIn.add {R : Subring K} {v w : σ → K}
    (hv : entriesIn R v) (hw : entriesIn R w) : entriesIn R (v + w) := fun a => R.add_mem (hv a) (hw a)

private theorem entriesIn.sub {R : Subring K} {v w : σ → K}
    (hv : entriesIn R v) (hw : entriesIn R w) : entriesIn R (v - w) := fun a => R.sub_mem (hv a) (hw a)

private theorem entriesIn.smul {R : Subring K} {r : K} {v : σ → K}
    (hr : r ∈ R) (hv : entriesIn R v) : entriesIn R (r • v) := fun a => R.mul_mem hr (hv a)

private theorem entriesIn.list_sum {R : Subring K} {α : Type*} (l : List α) {v : α → σ → K}
    (h : ∀ x ∈ l, entriesIn R (v x)) : entriesIn R (l.map v).sum := by
  induction l with
  | nil => intro a; exact R.zero_mem
  | cons x l ih =>
    exact (h x List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem dot_entriesIn {R : Subring K} {G : Matrix σ σ K} {v w : σ → K}
    (hG : ∀ a b, G a b ∈ R) (hv : entriesIn R v) (hw : entriesIn R w) :
    dot G v w ∈ R := by
  unfold dot dotProduct Matrix.mulVec
  exact R.sum_mem fun a _ => R.mul_mem (hv a)
    (R.sum_mem fun b _ => R.mul_mem (hG a b) (hw b))

private theorem bin_entriesIn {R : Subring K} {G : Matrix σ σ K} {a b pa pb : σ → K}
    (hG : ∀ i j, G i j ∈ R) (ha : entriesIn R a) (hb : entriesIn R b)
    (hpa : entriesIn R pa) (hpb : entriesIn R pb) :
    entriesIn R (bin G a b pa pb) := by
  unfold bin
  have htwo : (2 : K) ∈ R := by simpa only [one_add_one_eq_two] using R.add_mem R.one_mem R.one_mem
  exact (((hpa.sub hpb).smul (dot_entriesIn hG ha hb)).add
    (hb.smul (R.mul_mem htwo (dot_entriesIn hG ha hpb)))).sub
    (ha.smul (R.mul_mem htwo (dot_entriesIn hG hb hpa)))

private theorem tri_entriesIn {R : Subring K} {G : Matrix σ σ K} {a b c : σ → K}
    (hG : ∀ i j, G i j ∈ R) (ha : entriesIn R a) (hb : entriesIn R b) (hc : entriesIn R c) :
    entriesIn R (tri G a b c) := by
  unfold tri
  have htwo : (2 : K) ∈ R := by simpa only [one_add_one_eq_two] using R.add_mem R.one_mem R.one_mem
  exact ((hb.smul (R.mul_mem htwo (dot_entriesIn hG ha hc))).sub
    (hc.smul (dot_entriesIn hG ha hb))).sub (ha.smul (dot_entriesIn hG hb hc))

section Words

variable (channels : Finset (List ℕ))

private def channelsIn (x : List ℕ) : Finset (List ℕ) := channels.filter (fun X => X <:+: x)

private theorem channelsIn_subset {x w : List ℕ} (hx : x <:+: w) (hlen : x.length < w.length) :
    channelsIn channels x ⊆ (channelsIn channels w).erase w := by
  intro X hX
  obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hX
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hm, hi.trans hx⟩⟩
  intro h
  have hp := hi.length_le
  rw [h] at hp
  omega

private theorem channelsIn_disjoint (hC : ∀ X ∈ channels, X ≠ [])
    {x y : List ℕ} (hd : x.Disjoint y) :
    Disjoint (channelsIn channels x) (channelsIn channels y) := by
  rw [Finset.disjoint_left]
  intro X hx hy
  obtain ⟨hC', hx'⟩ := Finset.mem_filter.mp hx
  have hX := hC X hC'
  have ha := List.getLast_mem hX
  exact List.disjoint_left.mp hd (hx'.subset ha) ((Finset.mem_filter.mp hy).2.subset ha)

variable (G : Matrix σ σ K) (p : ℕ → σ → K)

private def regMass (w : List ℕ) : K := dot G (mom p w) (mom p w)

private def wordProduct (w : List ℕ) : K :=
  ∏ X ∈ channelsIn channels w, regMass G p X

private def properProduct (w : List ℕ) : K :=
  ∏ X ∈ (channelsIn channels w).erase w, regMass G p X

/-- Every recursive denominator belongs to the set of internal blocks of that tree.
Products over disjoint child trees share no block. -/
theorem ymNumer_denominator (R : Subring K) (e : ℕ → σ → K)
    (hG : ∀ i j, G i j ∈ R) (hp : ∀ a, entriesIn R (p a))
    (he : ∀ a, entriesIn R (e a))
    (hC : ∀ X ∈ channels, X ≠ [])
    (w : List ℕ) (hnd : w.Nodup)
    (hfull : ∀ X : List ℕ, X <:+: w → 2 ≤ X.length → X.length < w.length → X ∈ channels) :
    entriesIn R (properProduct channels G p w • numer G p e w) := by
  have hmom (x : List ℕ) : entriesIn R (mom p x) :=
    entriesIn.list_sum x (fun a _ => hp a)
  have hmass (x : List ℕ) : regMass G p x ∈ R := dot_entriesIn hG (hmom x) (hmom x)
  suffices h :
      ∀ x : List ℕ, x <:+: w →
        entriesIn R (properProduct channels G p x • numer G p e x) ∧
        (x.length < w.length → x ≠ [] → entriesIn R (wordProduct channels G p x • current G p e x)) from
    (h w (List.infix_refl w)).1
  intro x hx
  induction hlen : x.length using Nat.strong_induction_on generalizing x with
  | h m ih =>
    have hcur (u : List ℕ) (hu : u <:+: x) (hu0 : u ≠ []) (hlt : u.length < x.length) :
        entriesIn R (wordProduct channels G p u • current G p e u) :=
      (ih u.length (by omega) u (hu.trans hx) rfl).2 (hlt.trans_le hx.length_le) hu0
    have hndx : x.Nodup := hx.sublist.nodup hnd
    have hn : entriesIn R (properProduct channels G p x • numer G p e x) := by
      rw [numer, numerWith, smul_add, List.smul_sum, List.smul_sum, List.map_map, List.map_map]
      apply entriesIn.add
      · refine entriesIn.list_sum _ fun xy hxy => ?_
        obtain ⟨heq, h1, h2⟩ := mem_splits2.mp hxy
        obtain ⟨hi1, hi2⟩ := TensorSpecialization281.infix_of_mem_splits2 hxy
        obtain ⟨hl1, hl2⟩ := length_lt_of_mem_splits2 hxy
        let D₁ := channelsIn channels xy.1
        let D₂ := channelsIn channels xy.2
        have hsub : D₁ ∪ D₂ ⊆ (channelsIn channels x).erase x := by
          rw [Finset.union_subset_iff]
          exact ⟨channelsIn_subset channels hi1 hl1, channelsIn_subset channels hi2 hl2⟩
        have hd : Disjoint D₁ D₂ := by
          rw [← heq, List.nodup_append] at hndx
          exact channelsIn_disjoint channels hC (List.disjoint_left.mpr fun v hv hv' =>
            hndx.2.2 v hv v hv' rfl)
        let extra := ∏ X ∈ (channelsIn channels x).erase x \ (D₁ ∪ D₂), regMass G p X
        have hf : properProduct channels G p x =
            extra * (wordProduct channels G p xy.1 * wordProduct channels G p xy.2) := by
          rw [properProduct, ← Finset.prod_sdiff hsub, Finset.prod_union hd]
          rfl
        have hbin : bin G (wordProduct channels G p xy.1 • current G p e xy.1)
            (wordProduct channels G p xy.2 • current G p e xy.2) (mom p xy.1) (mom p xy.2) =
          (wordProduct channels G p xy.1 * wordProduct channels G p xy.2) •
            bin G (current G p e xy.1) (current G p e xy.2) (mom p xy.1) (mom p xy.2) := by
          rw [bin_smul_left, bin_smul_right, smul_smul]
        simp only [Function.comp_apply, hf]
        rw [← smul_smul, ← hbin]
        exact (bin_entriesIn hG (hcur _ hi1 h1 hl1) (hcur _ hi2 h2 hl2) (hmom _) (hmom _)).smul
          (R.prod_mem fun X _ => hmass X)
      · refine entriesIn.list_sum _ fun xyz hxyz => ?_
        obtain ⟨heq, h1, h2, h3⟩ := mem_splits3.mp hxyz
        obtain ⟨hi1, hi2, hi3⟩ := TensorSpecialization281.infix_of_mem_splits3 hxyz
        obtain ⟨hl1, hl2, hl3⟩ := length_lt_of_mem_splits3 hxyz
        let D₁ := channelsIn channels xyz.1
        let D₂ := channelsIn channels xyz.2.1
        let D₃ := channelsIn channels xyz.2.2
        have hsub : D₁ ∪ (D₂ ∪ D₃) ⊆ (channelsIn channels x).erase x := by
          rw [Finset.union_subset_iff, Finset.union_subset_iff]
          exact ⟨channelsIn_subset channels hi1 hl1, channelsIn_subset channels hi2 hl2,
            channelsIn_subset channels hi3 hl3⟩
        have hin : (xyz.1 ++ (xyz.2.1 ++ xyz.2.2)).Nodup := by
          rwa [← List.append_assoc, heq]
        rw [List.nodup_append, List.nodup_append] at hin
        have hd₂₃ : Disjoint D₂ D₃ := channelsIn_disjoint channels hC
          (List.disjoint_left.mpr fun v hv hv' => hin.2.1.2.2 v hv v hv' rfl)
        have hd₁ : Disjoint D₁ (D₂ ∪ D₃) := by
          rw [Finset.disjoint_union_right]
          exact ⟨channelsIn_disjoint channels hC (List.disjoint_left.mpr fun v hv hv' =>
            hin.2.2 v hv v (List.mem_append_left _ hv') rfl),
            channelsIn_disjoint channels hC (List.disjoint_left.mpr fun v hv hv' =>
              hin.2.2 v hv v (List.mem_append_right _ hv') rfl)⟩
        let extra := ∏ X ∈ (channelsIn channels x).erase x \ (D₁ ∪ (D₂ ∪ D₃)), regMass G p X
        have hf : properProduct channels G p x = extra * (wordProduct channels G p xyz.1 *
            (wordProduct channels G p xyz.2.1 * wordProduct channels G p xyz.2.2)) := by
          rw [properProduct, ← Finset.prod_sdiff hsub, Finset.prod_union hd₁, Finset.prod_union hd₂₃]
          rfl
        have htri : tri G (wordProduct channels G p xyz.1 • current G p e xyz.1)
            (wordProduct channels G p xyz.2.1 • current G p e xyz.2.1)
            (wordProduct channels G p xyz.2.2 • current G p e xyz.2.2) =
          (wordProduct channels G p xyz.1 *
            (wordProduct channels G p xyz.2.1 * wordProduct channels G p xyz.2.2)) •
            tri G (current G p e xyz.1) (current G p e xyz.2.1) (current G p e xyz.2.2) := by
          rw [tri_smul_left, tri_smul_middle, tri_smul_right, smul_smul, smul_smul, mul_assoc]
        simp only [Function.comp_apply, hf]
        rw [← smul_smul, ← htri]
        exact (tri_entriesIn hG (hcur _ hi1 h1 hl1) (hcur _ hi2 h2 hl2) (hcur _ hi3 h3 hl3)).smul
          (R.prod_mem fun X _ => hmass X)
    refine ⟨hn, fun hlt hnz => ?_⟩
    by_cases ho : x.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp ho
      rw [current_singleton]
      exact (he a).smul (R.prod_mem fun X _ => hmass X)
    · have h2 : 2 ≤ x.length := by
        have := List.length_pos_of_ne_nil hnz
        omega
      have hX : x ∈ channelsIn channels x :=
        Finset.mem_filter.mpr ⟨hfull x hx h2 (by omega), List.infix_refl x⟩
      have hfactor : wordProduct channels G p x = regMass G p x * properProduct channels G p x := by
        rw [wordProduct, properProduct, ← Finset.mul_prod_erase _ _ hX]
      rw [hfactor, current_of_two_le _ _ _ h2, smul_smul]
      change entriesIn R ((regMass G p x * properProduct channels G p x * (regMass G p x)⁻¹) • _)
      by_cases hz : regMass G p x = 0
      · simp only [hz, zero_mul, zero_smul]
        intro a
        exact R.zero_mem
      · rw [mul_comm (regMass G p x), mul_inv_cancel_right₀ hz]
        exact hn

theorem ymNumer_mul_all_channels (R : Subring K) (e : ℕ → σ → K)
    (hG : ∀ i j, G i j ∈ R) (hp : ∀ a, entriesIn R (p a))
    (he : ∀ a, entriesIn R (e a))
    (hC : ∀ X ∈ channels, X ≠ [])
    (w : List ℕ) (hnd : w.Nodup)
    (hfull : ∀ X : List ℕ, X <:+: w → 2 ≤ X.length → X.length < w.length → X ∈ channels)
    (hproper : ∀ X ∈ channels, X <:+: w ∧ X.length < w.length) :
    entriesIn R ((∏ X ∈ channels, dot G (mom p X) (mom p X)) • numer G p e w) := by
  have hs : (channelsIn channels w).erase w = channels := by
    ext X
    constructor
    · intro hX
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hX).2).1
    · intro hX
      have ⟨hi, hl⟩ := hproper X hX
      exact Finset.mem_erase.mpr ⟨by intro h; simp [h] at hl, Finset.mem_filter.mpr ⟨hX, hi⟩⟩
  have h := ymNumer_denominator channels G p R e hG hp he hC w hnd hfull
  simpa only [properProduct, hs, regMass] using h

end Words

end
end PionProjection.Contact
