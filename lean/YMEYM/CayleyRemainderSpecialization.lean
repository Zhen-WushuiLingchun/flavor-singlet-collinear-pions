import YMEYM.CayleyRemainderShape
import YMEYM.CayleyPairingSpecialization

/-! Regular specialization of the actual sum with its overlap graph removed.
The domain lists only nonzero endpoint channel norms; no soft conclusion is
an input. Label positions survive repeated or zero endpoint momenta.
-/
set_option autoImplicit false
namespace YMEYM.CayleyRemainderSpecialization
noncomputable section
open CayleyTrees CayleySoftRegular CayleySoftOverlap CayleyRemainderShape
open CayleyPairingSpecialization
open scoped Classical
variable {K V W α : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module (LaurentSeries K) W]
variable (B : LinearMap.BilinForm K V) (D : LinearMap.BilinForm (LaurentSeries K) W)
    (p : α → V) (q : α → W)

/-- Explicit finite channel exclusions, independent of every current value. -/
def RemainingChannels (w : List α) : Prop :=
  ∀ bs ∈ otherPartitions w, ∀ b ∈ bs, OddChannels B p b

theorem remainder_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (w : List α) (hr : RemainingChannels B p w) :
    Specializes (remainderSum D (w.map q)) (remainderSum B (w.map p)) := by
  have : CharZero (LaurentSeries K) :=
    (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance
  simp only [remainderSum, otherPartitions_map, List.map_map, Function.comp_def, graphTerm]
  apply specializes_sum
  intro bs hbs
  apply specializes_mul (vertex_specializes B D p q hpair bs)
  apply CayleySoftRegular.specializes_prod
  intro b hb
  exact current_specializes B D p q hpair b (hr bs hbs b hb)

theorem oddChannels_oddReg (w : List α) (hr : OddChannels B p w) :
    CayleyShuffleReverse.OddReg B (w.map p) := by
  intro u hu ho h3
  obtain ⟨c,hc,hmap⟩ := List.sublist_map_iff.mp hu.sublist
  rw [hmap]
  exact hr c hc (by simpa [hmap] using h3) (by simpa [hmap] using ho)

/-- The actual root partition with child sizes [1,1,|r|] supplies all odd
subword exclusions of the hard suffix. It is not the removed [1,|r|,1] graph. -/
theorem remaining_suffix (x a : α) (r : List α) (h3 : 3 ≤ r.length)
    (ho : r.length % 2 = 1) (hr : RemainingChannels B p (x :: (r ++ [a]))) :
    OddChannels B p (r ++ [a]).tail := by
  cases r with
  | nil => simp at h3
  | cons b rest =>
    let bs := [[x],[b],rest ++ [a]]
    have hm : bs ∈ oddSplits (x :: ((b::rest) ++ [a])) := by
      apply mem_oddSplits_iff.mpr
      simp [bs]
      simpa using ho
    have hn : bs ∈ otherPartitions (x :: ((b::rest) ++ [a])) := by
      simp only [otherPartitions, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨hm,?_⟩
      intro hshape
      have hmid := congrArg (fun ns : List ℕ => ns.getD 1 0) hshape
      simp only [bs,List.map_cons,List.map_nil,List.getD_cons_succ,List.getD_cons_zero,
        List.length_cons,List.length_nil,List.length_append] at hmid
      simp only [List.length_cons] at h3
      omega
    simpa using hr bs hn (rest++[a]) (by simp [bs])

theorem remainder_specializes_zero
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (x a : α) (r : List α) (h3 : 3 ≤ r.length) (ho : r.length % 2 = 1)
    (hx : p x = 0) (hn : ∀ i ∈ r, B (p i) (p i) = 0) (ha : B (p a) (p a) = 0)
    (hr : RemainingChannels B p (x :: (r ++ [a]))) :
    Specializes (rootRemainder D (q x) (q a) (r.map q)) (0 : K) := by
  have : CharZero (LaurentSeries K) :=
    (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance
  have h := remainder_specializes B D p q hpair (x :: (r ++ [a])) hr
  simp only [List.map_cons,List.map_nil,List.map_append,remainderSum_eq] at h
  rw [hx, DiskPionOverlap.rootRemainder_zero B (p a) (r.map p)
    (by simpa using ho) (by
      intro v hv; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv; exact hn i hi) ha (by
      have hs := oddChannels_oddReg B p _ (remaining_suffix B p x a r h3 ho hr)
      simpa only [List.map_tail,List.map_append,List.map_singleton] using hs)] at h
  exact h

def ProperChannels (w : List α) : Prop :=
  ∀ c : List α, c.Sublist w → 3 ≤ c.length → c.length % 2 = 1 → c.length < w.length →
    prop B (c.map p) ≠ 0

theorem lowerNumer_specializes
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (r : List α) (hr : ProperChannels B p r) :
    Specializes (numer D (r.map q)) (numer B (r.map p)) := by
  apply numerator_specializes_of_children B D p q hpair r
  intro bs hbs b hb
  apply current_specializes B D p q hpair b
  intro c hc h3 ho
  exact hr c (hc.trans (CayleyDegree.block_sublist hbs hb)) h3 ho
    (lt_of_le_of_lt hc.length_le (length_lt_of_mem_oddSplits hbs hb))

end
end YMEYM.CayleyRemainderSpecialization
