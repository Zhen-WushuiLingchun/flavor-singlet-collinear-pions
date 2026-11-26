import YMEYM.CayleySoftOverlap
import YMEYM.CayleyBoundarySoft
import YMEYM.DiskSource

/-! Exact overlap decomposition for every literal disk Cayley column.
No property of a supplied period matrix and no desired soft cancellation is
assumed. The final weighted lower-column identity remains an obligation.
-/
set_option autoImplicit false
namespace YMEYM.DiskPionOverlap
noncomputable section
open CayleyTrees DiskKernelRows CayleySoftOverlap
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def lowerVector (B : LinearMap.BilinForm K V) (k : ℕ → V) (r : List ℕ) : K :=
  numer B (r.map k)

def remainderVector (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (r : List ℕ) : K := rootRemainder B (k 1) ((1/2 : K) • P) (r.map k)

/-- The graph sum with the exceptional root graph removed has zero endpoint
value in the actual Cayley recursion. This domain admits a null hard prefix r.
Physical limits additionally require specialization of the remaining graphs. -/
theorem rootRemainder_zero (B : LinearMap.BilinForm K V) (a : V) (r : List V)
    (ho : r.length % 2 = 1) (hn : ∀ v ∈ r, B v v = 0) (ha : B a a = 0)
    (hr : CayleyShuffleReverse.OddReg B (r ++ [a]).tail) :
    rootRemainder B 0 a r = 0 := by
  have hz := CayleyBoundarySoft.numer_zero_cons B (r ++ [a])
    (by intro v hv; rcases List.mem_append.mp hv with h | h
        · exact hn v h
        · simpa using (List.mem_singleton.mp h ▸ ha)) hr
    (by simp only [List.length_append, List.length_singleton]; omega)
  rw [numer_decompose B 0 a r ho, graphTerm_root] at hz
  simpa [ha] using hz

/-- This holds throughout the nonzero soft parameter domain, not just at its
endpoint. The lower numerator is unamputated only with respect to the missing
leg x: it remains the actual Cayley `numer` of the hard word r. -/
theorem Cvec_decompose (B : LinearMap.BilinForm K V) (k : ℕ → V) (P : V)
    (n : ℕ) (hn : 6 ≤ n) (he : Even n)
    (hs : ∀ u v, B u v = B v u) (hx : B (k 1) (k 1) = 0) (hP : B P P = 0)
    (hc : k 1 + ((hardLabels n).map k).sum + P = 0) (hne : B (k 1) P ≠ 0)
    (r : List ℕ) (hr : r ∈ columns n) :
    DiskSource.Cvec B k P n r = (1/2 : K) * lowerVector B k r + remainderVector B k P r := by
  have hp : r.Perm (hardLabels n) := List.mem_permutations'.mp hr
  have hlen : (r.map k).length = n-3 := by simpa [hardLabels] using hp.length_eq
  have ho : (r.map k).length % 2 = 1 := by
    have := Nat.even_iff.mp he
    omega
  have hcons : k 1 + (r.map k).sum + P = 0 := by rw [(hp.map k).sum_eq]; exact hc
  have hw : ([k 1] ++ r.map k ++ [(1/2 : K) • P, (1/2 : K) • P]).dropLast =
      k 1 :: (r.map k ++ [(1/2 : K) • P]) := by
    have heq : [k 1] ++ r.map k ++ [(1/2 : K) • P, (1/2 : K) • P] =
        (k 1 :: (r.map k ++ [(1/2 : K) • P])) ++ [(1/2 : K) • P] := by simp
    rw [heq, List.dropLast_concat]
  rw [DiskSource.Cvec, amplitude, hw]
  exact numer_split_overlap B (k 1) P (r.map k) (1/2) (by omega) ho hs hx hP hcons hne

end
end YMEYM.DiskPionOverlap
