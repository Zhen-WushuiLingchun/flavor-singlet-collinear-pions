import YMEYM.CayleyRootSoftExtension

/-! Specialization of the actual prefixed quadratic row coefficient.
Only hard odd-current denominators are inverted at the endpoint. -/
namespace YMEYM.DiskQuadraticSpecialization
noncomputable section
open YMEYM.CayleyTrees YMEYM.CayleySoftRegular YMEYM.CayleyRowIdentity
open YMEYM.CayleyPairingSpecialization YMEYM.DiskOrdinaryAllN

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module (LaurentSeries K) W]
variable {α : Type*}
variable (B : V →ₗ[K] V →ₗ[K] K)
variable (D : W →ₗ[LaurentSeries K] W →ₗ[LaurentSeries K] LaurentSeries K)
variable (p : α → V) (q : α → W)

theorem Qpre_specializes
    (hB : ∀ v w, B v w = B w v) (hD : ∀ v w, D v w = D w v)
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (x a : α) (S : List α) (hr : OddSubwords B p (x :: S)) :
    Specializes (Qpre D (q x) (S.map q) (q a)) (Qpre B (p x) (S.map p) (p a)) := by
  simp only [Qpre, cuts1_map, List.map_map, Function.comp_def, List.length_map]
  apply specializes_sum
  intro t ht
  apply specializes_mul
  · exact specializes_mul (specializes_pow (specializes_neg specializes_one) _) (hpair _ _)
  · rw [hD _ (q a), hB _ (p a)]
    simp only [YvecPre, CayleyPairingSpecialization.ordAt_map, List.map_map, Function.comp_def]
    rw [YMEYM.CayleyShuffleReverse.B_sum_right, YMEYM.CayleyShuffleReverse.B_sum_right]
    apply specializes_sum
    intro r hrr
    have hp : (x :: r).Perm (x :: S) := by
      have h := List.Perm.cons x (perm_mem_ordAt hrr)
      rwa [mem_cuts1.mp ht] at h
    simpa only [List.map_cons] using
      Yword_pair_specializes B D p q hpair a (x :: r)
        ((hr.mono B p hp.subperm).channels B p)

theorem Qpre_zero_of_specialization
    (hB : ∀ v w, B v w = B w v) (hD : ∀ v w, D v w = D w v)
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (x a : α) (S : List α) (hr : OddSubwords B p (x :: S))
    (hz : Qpre D (q x) (S.map q) (q a) = 0) :
    Qpre B (p x) (S.map p) (p a) = 0 := by
  have h := Qpre_specializes B D p q hB hD hpair x a S hr
  rw [hz] at h
  exact specializes_unique h specializes_zero

theorem probe_sum_specializes (P : V) (Q : W)
    (hprobe : ∀ i, Specializes (D Q (q i)) (B P (p i))) (w : List α) :
    Specializes (D Q (w.map q).sum) (B P (w.map p).sum) := by
  rw [YMEYM.CayleyShuffleReverse.B_sum_right, YMEYM.CayleyShuffleReverse.B_sum_right]
  exact specializes_sum w _ _ (fun i _ => hprobe i)

theorem probeYword_specializes (P : V) (Q : W)
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (hprobe : ∀ i, Specializes (D Q (q i)) (B P (p i)))
    (w : List α) (hr : OddChannels B p w) :
    Specializes (D Q (Yword D (w.map q))) (B P (Yword B (w.map p))) := by
  simp only [Yword, evenSplits_map, List.map_map]
  rw [YMEYM.CayleyShuffleReverse.B_sum_right, YMEYM.CayleyShuffleReverse.B_sum_right]
  apply specializes_sum
  intro bs hbs
  dsimp only [Function.comp_def]
  simp only [map_smul, smul_eq_mul, List.length_map, List.map_map]
  apply specializes_mul
  · apply specializes_mul (specializes_pow (specializes_neg specializes_one) _)
    apply YMEYM.CayleySoftRegular.specializes_prod
    intro b hb
    apply current_specializes B D p q hpair b
    apply hr.mono B p
    have hf := (mem_evenSplits_iff.mp hbs).1
    rw [← hf]
    exact (List.infix_of_mem_flatten hb).sublist
  · simp only [oddSum, alt_map, ← List.map_flatten, total]
    exact probe_sum_specializes B D p q P Q hprobe _

theorem Qpre_probe_specializes (P : V) (Q : W)
    (hB : ∀ v w, B v w = B w v) (hD : ∀ v w, D v w = D w v)
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (hprobe : ∀ i, Specializes (D Q (q i)) (B P (p i)))
    (x : α) (S : List α) (hr : OddSubwords B p (x :: S)) :
    Specializes (Qpre D (q x) (S.map q) Q) (Qpre B (p x) (S.map p) P) := by
  simp only [Qpre, cuts1_map, List.map_map, Function.comp_def, List.length_map]
  apply specializes_sum
  intro t ht
  apply specializes_mul
  · apply specializes_mul (specializes_pow (specializes_neg specializes_one) _)
    rw [hD _ Q, hB _ P]
    exact hprobe _
  · rw [hD _ Q, hB _ P]
    simp only [YvecPre, CayleyPairingSpecialization.ordAt_map, List.map_map, Function.comp_def]
    rw [YMEYM.CayleyShuffleReverse.B_sum_right, YMEYM.CayleyShuffleReverse.B_sum_right]
    apply specializes_sum
    intro r hrr
    have hp : (x :: r).Perm (x :: S) := by
      have h := List.Perm.cons x (perm_mem_ordAt hrr)
      rwa [mem_cuts1.mp ht] at h
    simpa only [List.map_cons] using
      probeYword_specializes B D p q P Q hpair hprobe (x :: r)
        ((hr.mono B p hp.subperm).channels B p)

end
end YMEYM.DiskQuadraticSpecialization
