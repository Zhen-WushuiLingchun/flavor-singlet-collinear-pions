import YMEYM.DRCayleySeries20261018
import YMEYM.DRWordCoefficients20261018

/-! Actual Cayley coefficient specialization of the finite MC master.
The diagonal metric covers the physical Minkowski model in every finite D;
no inverse metric, positivity or rank condition enters these algebraic steps. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.CayleyCoefficients
noncomputable section
open Matrix TensorGenerators275 TensorWardYM282 WordSeries Maurer
open CayleyTrees CayleyRowIdentity CayleyShuffleSplits CayleyShuffleReverse
open Coefficients
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

def B (g : σ → K) : (σ → K) →ₗ[K] (σ → K) →ₗ[K] K := Matrix.toBilin' (Matrix.diagonal g)

theorem B_apply (g : σ → K) (a b : σ → K) : B g a b=∑ mu,g mu*a mu*b mu := by
  rw [B,Matrix.toBilin'_apply']
  simp only [dotProduct,Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro mu _
  ring

theorem B_symm (g : σ → K) (a b : σ → K) : B g a b=B g b a := by
  rw [B_apply,B_apply]
  apply Finset.sum_congr rfl
  intro mu _
  ring

theorem weight_mom (k : ℕ → σ → K) (w : Word) (mu : σ) :
    weight (fun i => k i mu) w=mom k w mu := by
  exact CayleySeries.weight_linear (LinearMap.proj mu) k w

def A (g : σ → K) (k : ℕ → σ → K) (w : Word) : σ → K :=
  Avec (CayleySeries.U (B g) k) (CayleySeries.Uinv (B g) k) k w
def mark (a : ℕ) (i : ℕ) : K := if i=a then 1 else 0
def O (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word) : K :=
  Om (CayleySeries.U (B g) k) (CayleySeries.Uinv (B g) k) (mark a) w
def E (g : σ → K) (k : ℕ → σ → K) (w : Word) : K := B g (mom k w) (A g k w)
def X (g : σ → K) (k : ℕ → σ → K) (w : Word) : σ → K := (2 : K)⁻¹ • A g k w
def Y (g : σ → K) (k : ℕ → σ → K) (a : ℕ) (w : Word) : K := (2 : K)⁻¹*O g k a w

theorem A_eq (g : σ → K) (k : ℕ → σ → K) (w : Word) :
    A g k w=CayleySeries.phase (K:=K) w • lvec (B g) (w.map k).reverse := by
  ext mu
  have h := CayleySeries.right_maurer_coefficient (B g) (LinearMap.proj mu) k w
  exact h

theorem E_eq_divergence (g : σ → K) (k : ℕ → σ → K) (w : Word) :
    E g k w=divergence (CayleySeries.U (B g) k) (CayleySeries.Uinv (B g) k) g k w := by
  simp only [E,B_apply,divergence,weight_mom,A]

theorem mass_eq_prop (g : σ → K) (k : ℕ → σ → K) (w : Word) :
    mass g k w=prop (B g) (w.map k) := by
  rw [prop]
  change (∑ mu,g mu*weight (fun i => k i mu) w^2)=B g (mom k w) (mom k w)
  rw [B_apply]
  apply Finset.sum_congr rfl
  intro mu _
  rw [weight_mom]
  ring

theorem mark_weight (a : ℕ) (w : Word) : weight (mark (K:=K) a) w=(w.count a : K) := by
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    change mark (K:=K) a i+weight (mark a) w=((i::w).count a : K)
    rw [ih]
    by_cases h : i=a
    · subst i; simp [mark,List.count_cons,add_comm]
    · simp [mark,List.count_cons,h,Ne.symm h]

theorem E_zero (g : σ → K) (k : ℕ → σ → K) (w : Word)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hr : OddReg (B g) (w.map k)) : E g k w=0 := by
  rw [E,A_eq,map_smul,smul_eq_mul]
  have hm : ∀ x∈(w.map k).reverse,B g x x=0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact hn i hi
  have he := B_total_lvec (B g) (B_symm g) hm (OddReg.reverse (B g) hr)
  rw [total_reverse] at he
  change CayleySeries.phase w*B g (total (w.map k)) (lvec (B g) (w.map k).reverse)=0
  rw [he,mul_zero]

theorem E_root (g : σ → K) (k : ℕ → σ → K) (w : Word)
    (ho : w.length%2=1) (hn : ∀ i∈w,B g (k i) (k i)=0)
    (hr : ProperOddReg (B g) (w.map k)) (hroot : prop (B g) (w.map k)=0) :
    E g k w=2*CayleySeries.phase w*CayleyTrees.numer (B g) (w.map k) := by
  rw [E,A_eq,map_smul,smul_eq_mul]
  have hm : ∀ x∈(w.map k).reverse,B g x x=0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact hn i hi
  have he := cayley_maurer_null_root (B g) (B_symm g) (w:=(w.map k).reverse)
    (by simpa using ho) hm (CayleySeries.proper_reverse (B g) hr) (by simpa [prop_reverse] using hroot)
  rw [total_reverse,numer_reverse] at he
  change CayleySeries.phase w*B g (total (w.map k)) (lvec (B g) (w.map k).reverse)=_
  rw [he]
  ring

theorem E_proper_zero (g : σ → K) (k : ℕ → σ → K) (w : Word)
    (hn : ∀ i∈w,B g (k i) (k i)=0) (hr : ProperOddReg (B g) (w.map k))
    (v : Word) (hv : v <:+: w) (hlt : v.length<w.length) : E g k v=0 := by
  apply E_zero g k v (fun i hi => hn i (hv.subset hi))
  have hmap : v.map k <:+: w.map k := by
    obtain ⟨a,b,hab⟩ := hv
    exact ⟨a.map k,b.map k,by simpa [List.map_append] using congrArg (List.map k) hab⟩
  exact hr.infix (B g) hmap (by simpa using hlt)

end
end YMEYM.PureYMDR20261018.CayleyCoefficients
