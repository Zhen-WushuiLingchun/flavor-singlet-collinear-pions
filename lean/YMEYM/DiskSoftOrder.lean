import YMEYM.DiskShiftFamily
import YMEYM.CayleySplitSoft

/-! Soft orders of the literal cubic disk kernel. Hard-hard terms in the phase
need not vanish at the soft endpoint. Only one soft factor is used from K3.
The additional two factors will come from the actual Cayley double-soft theorem. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace YMEYM.DiskSoftOrder
noncomputable section
open ChiralSoftRegular CayleySoftRegular DiskKernelRows
variable {K : Type*} [Field K] [CharZero K]

def Order (d : ℕ) (f : LaurentSeries K) : Prop :=
  ∃ u : PowerSeries K, f = inclusion (PowerSeries.X ^ d * u)

theorem order_zero (d : ℕ) : Order (K := K) d 0 := ⟨0, by simp⟩

theorem order_add {d : ℕ} {f g : LaurentSeries K} (hf : Order d f) (hg : Order d g) :
    Order d (f + g) := by
  obtain ⟨u, rfl⟩ := hf; obtain ⟨v, rfl⟩ := hg
  exact ⟨u+v, by simp [mul_add]⟩

theorem order_neg {d : ℕ} {f : LaurentSeries K} (hf : Order d f) : Order d (-f) := by
  obtain ⟨u,rfl⟩ := hf
  exact ⟨-u, by simp⟩

theorem order_sub {d : ℕ} {f g : LaurentSeries K} (hf : Order d f) (hg : Order d g) :
    Order d (f-g) := by simpa [sub_eq_add_neg] using order_add hf (order_neg hg)

theorem order_mul {d e : ℕ} {f g : LaurentSeries K} (hf : Order d f) (hg : Order e g) :
    Order (d+e) (f*g) := by
  obtain ⟨u,rfl⟩ := hf; obtain ⟨v,rfl⟩ := hg
  refine ⟨u*v, ?_⟩
  rw [← map_mul]; congr 1; ring

theorem order_of_regular {f : LaurentSeries K} (hf : f ∈ regular (K := K)) : Order 0 f := by
  obtain ⟨u,hu⟩ := RingHom.mem_range.mp hf
  exact ⟨u, by simpa using hu.symm⟩

theorem order_mul_regular {d : ℕ} {f g : LaurentSeries K}
    (hf : Order d f) (hg : g ∈ regular (K := K)) : Order d (f*g) := by
  simpa using order_mul hf (order_of_regular hg)

theorem regular_mul_order {d : ℕ} {f g : LaurentSeries K}
    (hf : f ∈ regular (K := K)) (hg : Order d g) : Order d (f*g) := by
  simpa [mul_comm] using order_mul_regular hg hf

theorem order_sum {α : Type*} (w : List α) (f : α → LaurentSeries K) (d : ℕ)
    (h : ∀ a ∈ w, Order d (f a)) : Order d ((w.map f).sum) := by
  induction w with
  | nil => simpa using order_zero (K := K) d
  | cons a w ih =>
    simpa using order_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem regular_of_specializes {f : LaurentSeries K} {a : K} (h : Specializes f a) :
    f ∈ regular (K := K) := by
  obtain ⟨u,hu,_⟩ := h
  exact RingHom.mem_range.mpr ⟨u,hu⟩

theorem regular_div_nat (a : ℕ) (ha : a ≠ 0) :
    ((a : LaurentSeries K)⁻¹) ∈ regular (K := K) := by
  apply regular_of_specializes
  exact specializes_inv (by exact ⟨(a : PowerSeries K),by simp,by simp⟩)
    (Nat.cast_ne_zero.mpr ha)

theorem E_regular (n : ℕ) (s : ℕ → ℕ → PowerSeries K) (l : ℕ) (r : List ℕ) :
    E n (fun i j => inclusion (s i j)) l r ∈ regular (K := K) := by
  apply regular_of_specializes
  exact DiskShiftFamily.E_specializes n _ (fun i j => PowerSeries.constantCoeff (s i j))
    (fun i j => ⟨s i j,rfl,rfl⟩) l r

theorem K1row_order (n : ℕ) (s : ℕ → ℕ → PowerSeries K)
    (hq : ∀ l, PowerSeries.X ∣ s l (n-1)) (r : List ℕ) :
    Order 1 (K1row n (fun i j => inclusion (s i j)) r) := by
  apply order_sum
  intro t ht
  apply regular_mul_order (regular_of_specializes (DiskShiftFamily.specializes_intCast (eta n t.1)))
  obtain ⟨u,hu⟩ := hq t.1
  exact ⟨u,by simp only [q,hu,pow_one]⟩

theorem K3row_order (n : ℕ) (s : ℕ → ℕ → PowerSeries K)
    (hq : ∀ l, PowerSeries.X ∣ s l (n-1)) (r : List ℕ) :
    Order 1 (K3row n (fun i j => inclusion (s i j)) r) := by
  apply order_sum
  intro t ht
  have hq1 : Order 1 (q n (fun i j => inclusion (s i j)) t.1) := by
    obtain ⟨u,hu⟩ := hq t.1
    exact ⟨u,by simp only [q,hu,pow_one]⟩
  have hqr : q n (fun i j => inclusion (s i j)) t.1 ∈ regular (K := K) :=
    RingHom.mem_range_self _ _
  apply regular_mul_order (regular_of_specializes (DiskShiftFamily.specializes_intCast (eta n t.1)))
  apply order_sub
  · apply order_mul_regular (order_mul_regular (order_neg hq1)
      ((regular (K := K)).pow_mem (E_regular n s t.1 t.2) 2)) (regular_div_nat 2 (by decide))
  · rw [pow_succ, div_eq_mul_inv]
    exact order_mul_regular (regular_mul_order ((regular (K := K)).pow_mem hqr 2) hq1)
      (regular_div_nat 6 (by decide))

theorem canonical_order_three (n : ℕ) (s : ℕ → ℕ → PowerSeries K)
    (hq : ∀ l, PowerSeries.X ∣ s l (n-1))
    (P2 : List ℕ → List ℕ → LaurentSeries K) (C : List ℕ → LaurentSeries K)
    (hp : ∀ r ∈ columns n, ∀ t ∈ columns n, P2 r t ∈ regular (K := K))
    (hc : ∀ r ∈ columns n, Order 2 (C r)) :
    Order 3 (diskSourceCanonical n (fun i j => inclusion (s i j)) P2 C) := by
  unfold diskSourceCanonical
  apply regular_mul_order (regular_of_specializes (DiskShiftFamily.specializes_two (K := K)))
  apply order_add
  · exact order_sum _ _ 3 (fun r hr => order_mul (d := 1) (e := 2) (K3row_order n s hq r) (hc r hr))
  · apply regular_mul_order
    · simpa using regular_div_nat (K := K) 6 (by decide)
    · apply order_sum
      intro r hr
      exact order_mul (d := 1) (e := 2) (K1row_order n s hq r)
        (order_sum _ _ 2 (fun t ht => regular_mul_order (hp r hr t ht) (hc t ht)))

end
end YMEYM.DiskSoftOrder
