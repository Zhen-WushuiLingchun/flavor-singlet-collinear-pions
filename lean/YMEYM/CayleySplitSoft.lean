import YMEYM.CayleyIntervalDomain

/-!
# The all-length collinear double-soft theorem under the positional domain

Final assembly. The physical hypotheses are only:

* `G` symmetric, `char K = 0`, `M.length ≥ 2` even (so `R = |hardWord l M r| ≥ 4` is even);
* null hard formal paths `seriesMetric G h h = 0` (`h ∈ hardWord l M r`), null `Q`
  (`toBilin' G Q Q = 0`), conservation `(hardWord l M r).sum + parent Q = 0` (`P = X·Q`);
* the positional domain `PositionalDomain G Q l M r` ((D1)+(D2)).

From these, `SafeRootChannels`, the two order-`X` poles, and both `Reg` conditions are *derived*
(`CayleyIntervalDomain`), and the repaired interpolation plus the rerooted zero-root endpoint give:

* `equal_split_soft`: `family G Q l M r (1/2) = inclusion (X² E)`;
* `equal_split_amplitude`: the same for the actual `CayleyTrees.amplitude` of the word
  `hardWord ++ [equalSoft Q, equalSoft Q]` (paper `eq:parent-c-soft`);
* `split_soft` / `split_amplitude`: for **every** split `z` (including `0` and `1`),
  `amplitude (metric G) ((hardWord l M r ++ [soft Q z, soft Q (1 - z)]).map lift) = inclusion (X² E_z)`.

No amplitude value, cyclicity, or soft expansion is a premise.
-/

set_option autoImplicit false

namespace YMEYM.CayleySplitSoft

open YMEYM.CayleyTrees YMEYM.ChiralSoftRegular YMEYM.CayleyCollinearInterpolation
  YMEYM.CayleyCollinearDomain

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The physical data of the collinear family. -/
structure Physical (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) : Prop where
  symm : ∀ i j, G i j = G j i
  two_le : 2 ≤ M.length
  even : M.length % 2 = 0
  cons : (hardWord l M r).sum + parent Q = 0
  null : ∀ h ∈ hardWord l M r, seriesMetric G h h = 0
  nullQ : Matrix.toBilin' G Q Q = 0
  domain : PositionalDomain G Q l M r

variable {G : Matrix ι ι K} {Q : ι → K}
variable {l : ι → PowerSeries K} {M : List (ι → PowerSeries K)} {r : ι → PowerSeries K}

theorem Physical.hardWord_even (h : Physical G Q l M r) : (hardWord l M r).length % 2 = 0 := by
  have := h.even; rw [hardWord_length]; omega

theorem Physical.cons_lift (h : Physical G Q l M r) :
    total ((hardWord l M r).map lift) + lift (parent Q) = 0 :=
  conservation_lift _ _ h.cons

theorem Physical.null_lift (h : Physical G Q l M r) :
    ∀ v ∈ (hardWord l M r).map lift, metric G v v = 0 :=
  CayleyCollinearInterpolation.null_lift G _ h.null

theorem Physical.parent_null (h : Physical G Q l M r) :
    metric G (lift (parent Q)) (lift (parent Q)) = 0 :=
  CayleyCollinearInterpolation.parent_null G Q h.nullQ

theorem Physical.null_l (h : Physical G Q l M r) : seriesMetric G l l = 0 :=
  h.null l (by simp [hardWord])

theorem Physical.null_r (h : Physical G Q l M r) : seriesMetric G r r = 0 :=
  h.null r (by simp [hardWord])

theorem Physical.safe (h : Physical G Q l M r) : SafeRootChannels G l M r :=
  safeRootChannels h.domain

variable [CharZero K]

/-- `D_L ≠ 0`. -/
theorem Physical.hDL (h : Physical G Q l M r) : prop (metric G) ((l :: M).map lift) ≠ 0 :=
  left_pole_ne_zero G h.symm Q l M r h.cons h.null_r h.nullQ h.domain.right

/-- `D_R ≠ 0`. -/
theorem Physical.hDR (h : Physical G Q l M r) : prop (metric G) ((M ++ [r]).map lift) ≠ 0 :=
  right_pole_ne_zero G h.symm Q l M r h.cons h.null_l h.nullQ h.domain.left

theorem Physical.reg (h : Physical G Q l M r) :
    CayleySingleSoft.Reg (metric G) ((hardWord l M r).map lift ++ [0]) :=
  reg_original h.symm h.domain h.even h.cons h.null_l h.null_r h.nullQ

theorem Physical.reg' (h : Physical G Q l M r) :
    CayleySingleSoft.Reg (metric G) (((M ++ [r]).map lift ++ [lift (parent Q)]) ++ 0 :: []) :=
  reg_rotated h.symm h.domain h.even h.cons h.null_l h.null_r h.nullQ

/-- **Equal-split double-soft zero** under the physical positional domain only. -/
theorem equal_split_soft (h : Physical G Q l M r) :
    ∃ E : PowerSeries K, family G Q l M r (1/2) = inclusion (PowerSeries.X ^ 2 * E) :=
  CayleyReroot.equal_split_zero G Q l M r h.two_le h.hardWord_even h.cons_lift h.null_lift
    h.parent_null h.hDL h.hDR h.safe h.reg h.reg'

/-- **Paper `eq:parent-c-soft`** for the actual `CayleyTrees.amplitude`: the amplitude of the hard
word followed by the two equal halves `X·Q/2` of the collinear pair is `O(X²)`. -/
theorem equal_split_amplitude (h : Physical G Q l M r) :
    ∃ E : PowerSeries K,
      amplitude (metric G) ((hardWord l M r ++ [equalSoft Q, equalSoft Q]).map lift) =
        inclusion (PowerSeries.X ^ 2 * E) := by
  obtain ⟨E, hE⟩ := equal_split_soft h
  exact ⟨E, by rw [← family_equal_split, hE]⟩

/-- The two endpoints of the split vanish. -/
theorem family_zero' (h : Physical G Q l M r) : family G Q l M r 0 = 0 :=
  family_zero G Q l M r h.hardWord_even h.null_lift h.reg

theorem family_one' (h : Physical G Q l M r) : family G Q l M r 1 = 0 :=
  CayleyReroot.family_one G Q l M r h.hardWord_even h.cons_lift h.null_lift h.parent_null h.reg'

/-- **Every split** `z` (including `0` and `1`): `family G Q l M r z = inclusion (X² E_z)`. -/
theorem split_soft (h : Physical G Q l M r) (z : K) :
    ∃ E : PowerSeries K, family G Q l M r z = inclusion (PowerSeries.X ^ 2 * E) := by
  obtain ⟨E, hE⟩ := amplitude_interpolation G Q l M r h.two_le h.cons_lift
    (h.null_lift (lift l) (by simp [hardWord])) (h.null_lift (lift r) (by simp [hardWord]))
    h.parent_null h.hDL h.hDR h.safe z
  refine ⟨E, ?_⟩
  rw [family_zero' h, family_one' h, mul_zero, mul_zero, add_zero, sub_zero] at hE
  exact hE

/-- **Every split, amplitude form**: the actual amplitude of `hardWord ++ [zP, (1−z)P]` is `O(X²)`. -/
theorem split_amplitude (h : Physical G Q l M r) (z : K) :
    ∃ E : PowerSeries K,
      amplitude (metric G) ((hardWord l M r ++ [soft Q z, soft Q (1 - z)]).map lift) =
        inclusion (PowerSeries.X ^ 2 * E) := by
  obtain ⟨E, hE⟩ := split_soft h z
  exact ⟨E, by rw [← family_physical, hE]⟩

end YMEYM.CayleySplitSoft
