import YMEYM.DiskTwoCurrentRecursion

/-! A division-free recurrence for the complete two-current contraction.
The coefficients are defined in any commutative ring, independently of BG. -/
set_option autoImplicit false
namespace YMEYM.DiskTwoCurrentLinear

open DiskPeriodBG DiskKernelRows DiskLeadingInsertion DiskKernelRecursion
open DiskKernelInverse DiskWeightedInsertion DiskEndpointOperator
open DiskWordConvolution DiskShufflePrimitive DiskLeadingShuffle
open DiskInsertionMass DiskInsertionQuadratic DiskLeadingDuality
open CayleyRowIdentity CayleyShuffleSplits DiskTwoCurrentRecursion

section Ring
variable {R : Type*} [CommRing R]

/-- Consume the column in reverse order. The only coefficient insertion is
the singleton source; all other operations are signed endpoint deletion. -/
def linearAux (t : ℕ → ℕ → R) : List ℕ → List ℕ → List ℕ → R
  | [], _, _ => 0
  | x :: D, U, V =>
      convolution (fun W => linearAux t D W V) (letter x) U +
      endpoint x (fun W => linearAux t D U W) V +
      ((1 :: U).map (t x)).sum * letter x V * (if U = D.reverse then 1 else 0)

def linearRec (t : ℕ → ℕ → R) (U V D : List ℕ) : R :=
  linearAux t D.reverse U V

theorem linearRec_nil (t : ℕ → ℕ → R) (U V : List ℕ) :
    linearRec t U V [] = 0 := rfl

theorem linearRec_snoc (t : ℕ → ℕ → R) (U V D : List ℕ) (x : ℕ) :
    linearRec t U V (D ++ [x]) =
      convolution (fun W => linearRec t W V D) (letter x) U +
      endpoint x (fun W => linearRec t U W D) V +
      ((1 :: U).map (t x)).sum * letter x V * (if U = D then 1 else 0) := by
  simp [linearRec, List.reverse_append, linearAux]

theorem endpoint_anchor (x : ℕ) (f : List ℕ → R) (U : List ℕ) (hx : x ≠ 1) :
    endpoint x f (1 :: U) = convolution (fun W => f (1 :: W)) (letter x) U := by
  unfold endpoint
  rw [convolution_cons, convolution_letter_left]
  have hl : (letter x (1 :: U) : R) = 0 := by
    simp [letter, Ne.symm hx]
  rw [hl, if_neg (Ne.symm hx)]
  ring

theorem convolution_congr_left_sublist (f g h : List ℕ → R) (A : List ℕ)
    (he : ∀ U, U.Sublist A → f U = g U) :
    convolution f h A = convolution g h A := by
  unfold convolution cutSum
  congr 1
  apply List.map_congr_left
  intro p hp
  change f p.1 * h p.2 = g p.1 * h p.2
  rw [he p.1 (by rw [← mem_cuts.mp hp]; exact List.sublist_append_left _ _)]

variable {S : Type*} [CommRing S]

theorem letter_map (f : R →+* S) (x : ℕ) (A : List ℕ) :
    f (letter x A) = letter x A := by
  by_cases h : A = [x] <;> simp [letter, h]

theorem convolution_map (f : R →+* S) (a b : List ℕ → R) (A : List ℕ) :
    f (convolution a b A) =
      convolution (fun U => f (a U)) (fun U => f (b U)) A := by
  simp only [convolution, cutSum, map_list_sum, List.map_map, Function.comp_def, map_mul]

theorem endpoint_map (f : R →+* S) (x : ℕ) (a : List ℕ → R) (A : List ℕ) :
    f (endpoint x a A) = endpoint x (fun U => f (a U)) A := by
  simp only [endpoint, map_sub, convolution_map, letter_map]

theorem linearAux_map (f : R →+* S) (t : ℕ → ℕ → R) (D U V : List ℕ) :
    f (linearAux t D U V) = linearAux (fun i j => f (t i j)) D U V := by
  induction D generalizing U V with
  | nil => simp [linearAux]
  | cons x D ih =>
    simp only [linearAux, map_add, map_mul, convolution_map, endpoint_map,
      letter_map, map_list_sum, List.map_map, Function.comp_def, ih]
    by_cases h : U = D.reverse <;> simp [h]

theorem linearRec_map (f : R →+* S) (t : ℕ → ℕ → R) (U V D : List ℕ) :
    f (linearRec t U V D) = linearRec (fun i j => f (t i j)) U V D :=
  linearAux_map f t D.reverse U V

end Ring

variable {K : Type*} [Field K]

theorem pairKLT_nil (s : ℕ → ℕ → K) (E V : List ℕ) : pairKLT s E V [] = 0 := by
  simp [pairKLT, pairCurrent_decomp, decomp2, List.permutations']

/-- The closed recursion has no current or denominator on the source term. -/
theorem pairKLT_anchor_snoc (s : ℕ → ℕ → K) (x : ℕ) (U V D : List ℕ)
    (hd : (D ++ [x]).Nodup) (h1 : 1 ∉ D ++ [x])
    (hU : Regular s (1 :: U)) (hV : Regular s V) :
    pairKLT s (1 :: U) V (D ++ [x]) =
      convolution (fun W => pairKLT s (1 :: W) V D) (letter x) U +
      endpoint x (fun W => pairKLT s (1 :: U) W D) V +
      ((1 :: U).map (sp s x)).sum * letter x V * (if U = D then 1 else 0) := by
  have hx : x ≠ 1 := by intro he; subst x; exact h1 (by simp)
  have h1D : 1 ∉ D := fun h => h1 (List.mem_append_left _ h)
  rw [pairKLT_snoc s x (1 :: U) V D hd hU hV,
    endpoint_anchor x _ U hx, leadingKLT_anchor s U D hd.of_append_left h1D hU]

/-- Constructive all-length locality of the actual two-leading-current KLT
sum. Only the two currents' own generic denominator domains are assumed. -/
theorem pairKLT_eq_linearRec (s : ℕ → ℕ → K) (U V D : List ℕ)
    (hd : D.Nodup) (h1 : 1 ∉ D)
    (hU : Regular s (1 :: U)) (hV : Regular s V) :
    pairKLT s (1 :: U) V D = linearRec (sp s) U V D := by
  induction D using List.reverseRecOn generalizing U V with
  | nil => rw [pairKLT_nil, linearRec_nil]
  | append_singleton D x ih =>
    rw [pairKLT_anchor_snoc s x U V D hd h1 hU hV, linearRec_snoc]
    have h1D : 1 ∉ D := fun h => h1 (List.mem_append_left _ h)
    have hleft :
        convolution (fun W => pairKLT s (1 :: W) V D) (letter x) U =
          convolution (fun W => linearRec (sp s) W V D) (letter x) U := by
      apply convolution_congr_left_sublist
      intro W hW
      exact ih W V hd.of_append_left h1D
        (regular_sublist s hU (hW.cons_cons 1)) hV
    have hright : endpoint x (fun W => pairKLT s (1 :: U) W D) V =
        endpoint x (fun W => linearRec (sp s) U W D) V := by
      apply endpoint_congr_sublist
      intro W hW
      exact ih U W hd.of_append_left h1D hU (regular_sublist s hV hW)
    rw [hleft, hright]

end YMEYM.DiskTwoCurrentLinear
