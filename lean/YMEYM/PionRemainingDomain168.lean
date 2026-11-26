import YMEYM.CayleyRemainingBlocks
import YMEYM.PhysicalMassDictionary160

/-! The actual nonzero endpoint channels required by the 055 pion remainder.
The sole excluded hard root is derived from the positional shape of the
removed partition. -/
set_option autoImplicit false
namespace YMEYM.PionRemainingDomain168
noncomputable section
open CayleyTrees CayleyRemainderShape CayleyRemainderSpecialization
open DiskPeriodBG DiskKernelRows PhysicalMassDictionary160
open scoped Classical

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

private theorem sublist_tail_eq_of_perm {c r : List ℕ} {a : ℕ}
    (hc : c.Sublist (r ++ [a])) (ha : a ∉ r) (hp : c.Perm r) : c = r := by
  obtain ⟨u,v,he,hu,hv⟩ := List.sublist_append_iff.mp hc
  have hca : a ∉ c := by
    intro hac
    exact ha (hp.mem_iff.mp hac)
  cases v with
  | nil =>
      simp only [List.append_nil] at he
      subst c
      exact hu.eq_of_length (by simpa using hp.length_eq)
  | cons z zs =>
      have hz : z = a := by
        have hm : z ∈ ([a] : List ℕ) := hv.subset (by simp)
        simpa using hm
      have hzc : z ∈ c := by rw [he]; simp
      exact (hca (hz ▸ hzc)).elim

omit [CharZero K] in
private theorem remaining_of_other_mass
    (B : LinearMap.BilinForm K V) (p : ℕ → V) (x a : ℕ) (r : List ℕ)
    (hs : ∀ v w, B v w = B w v)
    (hx : p x = 0) (hxnr : x ∉ r) (hanr : a ∉ r)
    (hrne : r ≠ []) (hodd : r.length % 2 = 1)
    (hnull : ∀ i ∈ r ++ [a], B (p i) (p i) = 0)
    (hother : ∀ T : List ℕ, T.Sublist (r ++ [a]) → 2 ≤ T.length →
      T.length < (r ++ [a]).length → ¬ T.Perm r →
      sA (pairTable B p) T ≠ 0) :
    RemainingChannels B p (x :: (r ++ [a])) := by
  intro bs hbs b hb c hc h3 ho
  have hp : bs ∈ oddSplits (x :: (r ++ [a])) := (List.mem_filter.mp hbs).1
  have hbl := length_add_two_le_of_mem_oddSplits hp hb
  have hcb := hc.length_le
  have htail : (r ++ [a]).length = r.length + 1 := by simp
  have hwlen : (x :: (r ++ [a])).length = r.length + 2 := by simp
  have hcw : c.Sublist (x :: (r ++ [a])) :=
    hc.trans (CayleyDegree.block_sublist hp hb)
  rcases List.sublist_cons_iff.mp hcw with hctail | ⟨d, rfl, hdtail⟩
  · have hlt : c.length < (r ++ [a]).length := by
      omega
    have hnot : ¬ c.Perm r := by
      intro hperm
      have hceq := sublist_tail_eq_of_perm hctail hanr hperm
      have hbeq : c = b := hc.eq_of_length (by
        have hlen := hperm.length_eq
        omega)
      have hrmem : r ∈ bs := by simpa [← hceq, hbeq] using hb
      exact (CayleyRemainingBlocks.remaining_block_ne x a r hrne hxnr hanr bs hbs) hrmem
    have hnullc : ∀ i ∈ c, B (p i) (p i) = 0 :=
      fun i hi => hnull i (hctail.subset hi)
    rw [← mass_pairTable B p hs c hnullc]
    exact hother c hctail (by omega) hlt hnot
  · have hlt : d.length < (r ++ [a]).length := by
      have hdl : (x :: d).length = d.length + 1 := by simp
      omega
    have hnot : ¬ d.Perm r := by
      intro hperm
      have hlen := hperm.length_eq
      simp only [List.length_cons] at h3 ho hcb
      omega
    have hnulld : ∀ i ∈ d, B (p i) (p i) = 0 :=
      fun i hi => hnull i (hdtail.subset hi)
    have hm := hother d hdtail (by simpa using h3) hlt hnot
    rw [mass_pairTable B p hs d hnulld] at hm
    simpa [CayleyTrees.prop, CayleyTrees.total, hx] using hm

omit [CharZero K] in
private theorem proper_of_other_mass
    (B : LinearMap.BilinForm K V) (p : ℕ → V) (a : ℕ) (r : List ℕ)
    (hs : ∀ v w, B v w = B w v)
    (hnull : ∀ i ∈ r ++ [a], B (p i) (p i) = 0)
    (hother : ∀ T : List ℕ, T.Sublist (r ++ [a]) → 2 ≤ T.length →
      T.length < (r ++ [a]).length → ¬ T.Perm r →
      sA (pairTable B p) T ≠ 0) :
    ProperChannels B p r := by
  intro c hc h3 _ hlt
  have hctail : c.Sublist (r ++ [a]) := hc.trans (List.sublist_append_left _ _)
  have hnullc : ∀ i ∈ c, B (p i) (p i) = 0 :=
    fun i hi => hnull i (hctail.subset hi)
  rw [← mass_pairTable B p hs c hnullc]
  apply hother c hctail (by omega)
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro hperm
    have := hperm.length_eq
    omega

omit [CharZero K] in
theorem remaining_columns
    (B : LinearMap.BilinForm K V) (p : ℕ → V) (n : ℕ)
    (hn : Even n) (hn6 : 6 ≤ n)
    (hs : ∀ v w, B v w = B w v)
    (hp1 : p 1 = 0)
    (hnull : ∀ i ∈ hardLabels n ++ [n - 1], B (p i) (p i) = 0)
    (hother : ∀ r ∈ columns n, ∀ T : List ℕ,
      T.Sublist (r ++ [n - 1]) → 2 ≤ T.length →
      T.length < (r ++ [n - 1]).length → ¬ T.Perm r →
      sA (pairTable B p) T ≠ 0) :
    ∀ r ∈ columns n, RemainingChannels B p (1 :: (r ++ [n - 1])) := by
  intro r hr
  have hperm : r.Perm (hardLabels n) := List.mem_permutations'.mp hr
  have hlen : r.length = n - 3 := by simpa [hardLabels] using hperm.length_eq
  have hodd : r.length % 2 = 1 := by
    have he := Nat.even_iff.mp hn
    omega
  have hrne : r ≠ [] := by intro hz; simp [hz] at hlen; omega
  have hxnr : 1 ∉ r := by
    intro hm
    have hi : 1 ∈ hardLabels n := hperm.mem_iff.mp hm
    have hj := List.mem_range'.mp hi
    omega
  have hanr : n - 1 ∉ r := by
    intro hm
    have hi : n - 1 ∈ hardLabels n := hperm.mem_iff.mp hm
    have hj := List.mem_range'.mp hi
    omega
  have hnullr : ∀ i ∈ r ++ [n - 1], B (p i) (p i) = 0 := by
    intro i hi
    rcases List.mem_append.mp hi with hir | hia
    · exact hnull i (List.mem_append_left _ (hperm.mem_iff.mp hir))
    · exact hnull i (List.mem_append_right _ hia)
  exact remaining_of_other_mass B p 1 (n - 1) r hs hp1 hxnr hanr hrne hodd
    hnullr (hother r hr)

omit [CharZero K] in
theorem proper_columns
    (B : LinearMap.BilinForm K V) (p : ℕ → V) (n : ℕ)
    (_hn : Even n) (_hn6 : 6 ≤ n)
    (hs : ∀ v w, B v w = B w v)
    (hnull : ∀ i ∈ hardLabels n ++ [n - 1], B (p i) (p i) = 0)
    (hother : ∀ r ∈ columns n, ∀ T : List ℕ,
      T.Sublist (r ++ [n - 1]) → 2 ≤ T.length →
      T.length < (r ++ [n - 1]).length → ¬ T.Perm r →
      sA (pairTable B p) T ≠ 0) :
    ∀ r ∈ columns n, ProperChannels B p r := by
  intro r hr
  have hperm : r.Perm (hardLabels n) := List.mem_permutations'.mp hr
  have hnullr : ∀ i ∈ r ++ [n - 1], B (p i) (p i) = 0 := by
    intro i hi
    rcases List.mem_append.mp hi with hir | hia
    · exact hnull i (List.mem_append_left _ (hperm.mem_iff.mp hir))
    · exact hnull i (List.mem_append_right _ hia)
  exact proper_of_other_mass B p (n - 1) r hs hnullr (hother r hr)

end
end YMEYM.PionRemainingDomain168
