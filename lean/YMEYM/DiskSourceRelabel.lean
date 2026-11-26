import YMEYM.DiskPeriodRegular

/-! Kinematics-aware source interfaces. Relabeling changes both the momenta
and the Mandelstam input of the period; a frozen numerical table is not reused. -/

set_option autoImplicit false
namespace YMEYM.DiskSourceRelabel
noncomputable section

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def diskSourceOf (B : LinearMap.BilinForm K V)
    (P2of : ℕ → (ℕ → ℕ → K) → List ℕ → List ℕ → K)
    (k : ℕ → V) (P : V) (n : ℕ) : K :=
  DiskSource.diskSource B k P n (P2of n (DiskSource.mandelstam B k P n))

def diskSourceWordOf (B : LinearMap.BilinForm K V)
    (P2of : ℕ → (ℕ → ℕ → K) → List ℕ → List ℕ → K)
    (k : ℕ → V) (P : V) (n : ℕ) (w : List ℕ) : K :=
  diskSourceOf B P2of (DiskSource.relabel k w) P n

omit [CharZero K] in
theorem diskSourceWordOf_stdWord (B : LinearMap.BilinForm K V)
    (P2of : ℕ → (ℕ → ℕ → K) → List ℕ → List ℕ → K)
    (k : ℕ → V) (P : V) (n : ℕ) :
    diskSourceWordOf B P2of k P n (DiskSource.stdWord n) = diskSourceOf B P2of k P n := by
  simp only [diskSourceWordOf, DiskSource.relabel_stdWord]

omit [AddCommGroup V] in
theorem relabel_hard_word (k : ℕ → V) (n : ℕ) (w : List ℕ) (hlen : w.length = n - 2) :
    ((List.range (n - 2)).map fun i => DiskSource.relabel k w (i + 1)) = w.map k := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    have hlt : i < w.length := by simpa using hj
    simp only [List.getElem_map, List.getElem_range]
    simp [DiskSource.relabel, show 1 ≤ i + 1 by omega,
      show i + 1 ≤ w.length by omega, hlt]

def regularDiskSixWord (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V) (w : List ℕ) : K :=
  DiskPeriodRegular.regularDiskSix B (DiskSource.relabel k w) P

/-- Any four-letter word with physical relabeled kinematics uses the freshly
evaluated regular period. No untransformed numerical period table is supplied. -/
theorem regularDiskSixWord_eq_treeSum (B : LinearMap.BilinForm K V)
    (k : ℕ → V) (P : V) (w : List ℕ) (hlen : w.length = 4)
    (hsymm : ∀ v u, B v u = B u v)
    (hnull : ∀ i, 1 ≤ i → i ≤ 6 - 2 →
      B (DiskSource.relabel k w i) (DiskSource.relabel k w i) = 0)
    (hP : B P P = 0)
    (hcons : (∑ i ∈ Finset.Icc 1 (6 - 2), DiskSource.relabel k w i) + P = 0)
    (hreg : DiskSource.RegularChannels B (DiskSource.relabel k w) P 6) :
    regularDiskSixWord B k P w = ChiralAction.treeSum B P (w.map k) := by
  unfold regularDiskSixWord
  rw [DiskPeriodRegular.regularDiskSix_eq_treeSum B _ P hsymm hnull hP hcons hreg,
    relabel_hard_word k 6 w hlen]

end
end YMEYM.DiskSourceRelabel
