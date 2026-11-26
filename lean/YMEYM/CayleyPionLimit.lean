import YMEYM.CayleyRemainderSpecialization

/-! Physical (regular power-series) value of a Cayley column at the overlapping
pion/collinear endpoint. The limit is derived after cancellation of the actual
root propagator; a zero denominator is never specialized or inverted.
-/
set_option autoImplicit false
namespace YMEYM.CayleyPionLimit
noncomputable section
open CayleyTrees CayleySoftRegular CayleySoftOverlap CayleyRemainderSpecialization
variable {K V W α : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module (LaurentSeries K) W]

theorem numerator_specializes_half
    (B : LinearMap.BilinForm K V) (D : LinearMap.BilinForm (LaurentSeries K) W)
    (p : α → V) (q : α → W)
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (x a : α) (r : List α) (P : W) (h3 : 3 ≤ r.length) (ho : r.length % 2 = 1)
    (hx : p x = 0) (hn : ∀ i ∈ r, B (p i) (p i) = 0) (ha : B (p a) (p a) = 0)
    (hr : RemainingChannels B p (x :: (r ++ [a]))) (hl : ProperChannels B p r)
    (hs : ∀ u v, D u v = D v u) (hqx : D (q x) (q x) = 0) (hP : D P P = 0)
    (hc : q x + (r.map q).sum + P = 0) (hne : D (q x) P ≠ 0)
    (hqa : q a = (1/2 : LaurentSeries K) • P) :
    Specializes (numer D (q x :: (r.map q ++ [q a])))
      ((1/2 : K) * numer B (r.map p)) := by
  have : CharZero (LaurentSeries K) :=
    (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance
  have hrem := remainder_specializes_zero B D p q hpair x a r h3 ho hx hn ha hr
  rw [hqa] at hrem ⊢
  rw [numer_split_overlap D (q x) P (r.map q) (1/2) (by simpa using h3)
    (by simpa using ho) hs hqx hP hc hne]
  have hhalf : Specializes (1/2 : LaurentSeries K) (1/2 : K) := by
    simpa only [one_add_one_eq_two, one_div] using (specializes_inv
      (specializes_add (specializes_one (K:=K)) (specializes_one (K:=K))) (by norm_num))
  simpa using specializes_add
    (specializes_mul hhalf (lowerNumer_specializes B D p q hpair r hl)) hrem

/-- Direct statement for every column of the literal disk source. The missing
root leg and the final input are the same half-collinear momentum. -/
theorem Cvec_specializes_half
    (B : LinearMap.BilinForm K V) (D : LinearMap.BilinForm (LaurentSeries K) W)
    (p : ℕ → V) (q : ℕ → W) (P : W)
    (hpair : ∀ i j, Specializes (D (q i) (q j)) (B (p i) (p j)))
    (n : ℕ) (hn : 6 ≤ n) (he : Even n) (r : List ℕ) (hr : r ∈ DiskKernelRows.columns n)
    (hx : p 1 = 0) (hnull : ∀ i ∈ r, B (p i) (p i) = 0)
    (ha : B (p (n-1)) (p (n-1)) = 0)
    (hreg : RemainingChannels B p (1 :: (r ++ [n-1]))) (hl : ProperChannels B p r)
    (hs : ∀ u v, D u v = D v u) (hqx : D (q 1) (q 1) = 0) (hP : D P P = 0)
    (hc : q 1 + ((DiskKernelRows.hardLabels n).map q).sum + P = 0)
    (hne : D (q 1) P ≠ 0) (hqa : q (n-1) = (1/2 : LaurentSeries K) • P) :
    Specializes (DiskSource.Cvec D q P n r)
      ((1/2 : K) * DiskPionOverlap.lowerVector B p r) := by
  have : CharZero (LaurentSeries K) :=
    (RingHom.charZero_iff (HahnSeries.C_injective (R := K) (Γ := ℤ))).mp inferInstance
  have hp : r.Perm (DiskKernelRows.hardLabels n) := List.mem_permutations'.mp hr
  have hlen : r.length = n-3 := by simpa [DiskKernelRows.hardLabels] using hp.length_eq
  have ho : r.length % 2 = 1 := by have := Nat.even_iff.mp he; omega
  have hcons : q 1 + (r.map q).sum + P = 0 := by rw [(hp.map q).sum_eq]; exact hc
  have hh := numerator_specializes_half B D p q hpair 1 (n-1) r P (by omega) ho
    hx hnull ha hreg hl hs hqx hP hcons hne hqa
  rw [hqa] at hh
  have hw : ([q 1] ++ r.map q ++ [(1/2 : LaurentSeries K) • P, (1/2 : LaurentSeries K) • P]).dropLast =
      q 1 :: (r.map q ++ [(1/2 : LaurentSeries K) • P]) := by
    have heq : [q 1] ++ r.map q ++ [(1/2 : LaurentSeries K) • P, (1/2 : LaurentSeries K) • P] =
        (q 1 :: (r.map q ++ [(1/2 : LaurentSeries K) • P])) ++ [(1/2 : LaurentSeries K) • P] := by simp
    rw [heq,List.dropLast_concat]
  simpa only [DiskSource.Cvec, amplitude, hw, DiskPionOverlap.lowerVector] using hh

end
end YMEYM.CayleyPionLimit
