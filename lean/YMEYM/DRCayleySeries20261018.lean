import YMEYM.DRMaurerAlgebra20261018
import YMEYM.CayleyRootDefect20261018

/-! Ordinary word-series Cayley group element, its actual inverse and right
Maurer coefficient. The sign conversion is explicit: the predecessor uses
the parity-twisted product, whereas literal275 uses the ordinary product.
The final root identity retains the amputated Cayley numerator. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.CayleySeries

noncomputable section

open WordSeries CayleyTrees CayleyRowIdentity CayleyShuffleSplits CayleyShuffleReverse
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def phase (w : List ℕ) : K := (-1 : K)^(w.length/2)

theorem phase_twist_nat (a b : ℕ) :
    (-1 : K)^(a/2)*(-1 : K)^(b/2) =
      (-1 : K)^((a+b)/2)*(if a%2=1 ∧ b%2=1 then -1 else 1) := by
  rcases Nat.even_or_odd' a with ⟨m,rfl|rfl⟩ <;>
    rcases Nat.even_or_odd' b with ⟨n,rfl|rfl⟩
  all_goals simp only [show (2*m)/2=m by omega,show (2*n)/2=n by omega,
    show (2*m+1)/2=m by omega,show (2*n+1)/2=n by omega]
  · rw [if_neg (by omega),show (2*m+2*n)/2=m+n by omega,pow_add,mul_one]
  · rw [if_neg (by omega),show (2*m+(2*n+1))/2=m+n by omega,pow_add,mul_one]
  · rw [if_neg (by omega),show (2*m+1+2*n)/2=m+n by omega,pow_add,mul_one]
  · rw [if_pos (by omega),show (2*m+1+(2*n+1))/2=m+n+1 by omega,pow_add,
      pow_succ,pow_add]
    ring

theorem phase_twist (a b : List ℕ) :
    phase (K:=K) a*phase b = phase (a++b)*eps K a b := by
  simpa only [phase,List.length_append,eps] using phase_twist_nat (K:=K) a.length b.length

def U (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) : Series K :=
  ⟨fun w => phase w*u B (w.map k)⟩
def Uinv (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) : Series K :=
  ⟨fun w => phase w*ubar B (w.map k)⟩

theorem inverse_left (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) :
    Uinv B k*U B k=1 := by
  ext w
  rw [coeff_mul,conv_eq_cuts]
  change ((cuts w).map fun ab =>
    (phase (K:=K) ab.1*ubar B (ab.1.map k))*(phase ab.2*u B (ab.2.map k))).sum=unit w
  have hp : ∀ ab ∈ cuts w,
      (phase (K:=K) ab.1*ubar B (ab.1.map k))*(phase ab.2*u B (ab.2.map k)) =
        phase w*(eps K (ab.1.map k) (ab.2.map k)*ubar B (ab.1.map k)*u B (ab.2.map k)) := by
    intro ab hab
    have hs := phase_twist (K:=K) ab.1 ab.2
    rw [mem_cuts.mp hab] at hs
    have he : eps K (ab.1.map k) (ab.2.map k)=eps K ab.1 ab.2 := by simp [eps]
    rw [he]
    linear_combination hs*ubar B (ab.1.map k)*u B (ab.2.map k)
  rw [List.map_congr_left hp,List.sum_map_mul_left]
  have hc := conv_eq B (w.map k)
  rw [CayleyShuffleSplits.conv,cuts_map,List.map_map] at hc
  change ((cuts w).map fun ab =>
    eps K (ab.1.map k) (ab.2.map k)*ubar B (ab.1.map k)*u B (ab.2.map k)).sum = _ at hc
  rw [hc]
  by_cases hw : w=[]
  · simp [hw,phase,unit]
  · simp [hw,unit]

theorem inverse_right (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) :
    U B k*Uinv B k=1 := by
  ext w
  have h := congrArg (fun f : Series K => f.coeff w.reverse) (inverse_left B k)
  rw [coeff_mul,conv_reverse] at h
  have hu : (fun v => (U B k).coeff v.reverse)=(U B k).coeff := by
    funext v; simp [U,phase,List.map_reverse,u_reverse]
  have hv : (fun v => (Uinv B k).coeff v.reverse)=(Uinv B k).coeff := by
    funext v; simp [Uinv,phase,List.map_reverse,ubar_reverse]
  rw [hu,hv] at h
  change conv (U B k).coeff (Uinv B k).coeff w=unit w
  simpa [unit] using h

theorem weight_linear (ell : V →ₗ[K] K) (k : ℕ → V) (w : List ℕ) :
    weight (fun i => ell (k i)) w=ell (total (w.map k)) := by
  simp [weight,total,map_list_sum,List.map_map,Function.comp_def]

theorem lvec_reverse_linear (B : V →ₗ[K] V →ₗ[K] K) (ell : V →ₗ[K] K)
    (w : List V) : ell (lvec B w.reverse)=
      ((cuts w).map fun ab =>
        (eps K ab.1 ab.2*u B ab.1*ubar B ab.2)*ell (total ab.1)).sum := by
  rw [lvec,map_list_sum]
  simp only [List.map_map,Function.comp_def,map_smul,smul_eq_mul]
  rw [sum_cuts_reverse]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ab _
  rw [u_reverse,ubar_reverse,total_reverse]
  have he : eps K ab.2.reverse ab.1.reverse=eps K ab.1 ab.2 := by
    simp only [eps,List.length_reverse]
    congr 1
    exact propext and_comm
  rw [he]
  ring

/-- The actual right MC coefficient, with the ordinary/twisted sign fixed. -/
theorem right_maurer_coefficient (B : V →ₗ[K] V →ₗ[K] K)
    (ell : V →ₗ[K] K) (k : ℕ → V) (w : List ℕ) :
    (Maurer.J (U B k) (Uinv B k) (fun i => ell (k i))).coeff w =
      phase w*ell (lvec B (w.map k).reverse) := by
  rw [Maurer.J,coeff_mul,conv_eq_cuts,lvec_reverse_linear,cuts_map,List.map_map,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ab hab
  dsimp only [Function.comp_def]
  change (weight (fun i => ell (k i)) ab.1*(phase ab.1*u B (ab.1.map k)))*
      (phase ab.2*ubar B (ab.2.map k)) = _
  rw [weight_linear]
  have hs := phase_twist (K:=K) ab.1 ab.2
  rw [mem_cuts.mp hab] at hs
  have he : eps K (ab.1.map k) (ab.2.map k)=eps K ab.1 ab.2 := by simp [eps]
  rw [he]
  linear_combination hs*u B (ab.1.map k)*ubar B (ab.2.map k)*ell (total (ab.1.map k))

theorem proper_reverse (B : V →ₗ[K] V →ₗ[K] K) {w : List V}
    (h : ProperOddReg B w) : ProperOddReg B w.reverse := by
  intro c hc hlt ho h3
  have hr : c.reverse <:+: w := by
    have hh := List.reverse_infix.mpr hc
    rwa [List.reverse_reverse] at hh
  rw [←List.reverse_reverse c,prop_reverse]
  exact h c.reverse hr (by simpa using hlt) (by simpa using ho) (by simpa using h3)

/-- The MC divergence at an odd root, without dividing its mass. -/
theorem right_maurer_root_defect (B : V →ₗ[K] V →ₗ[K] K)
    (hsymm : ∀ v w,B v w=B w v) (k : ℕ → V) (w : List ℕ)
    (ho : w.length%2=1) (hn : ∀ i∈w,B (k i) (k i)=0)
    (hr : ProperOddReg B (w.map k)) :
    (Maurer.J (U B k) (Uinv B k) (fun i => B (total (w.map k)) (k i))).coeff w =
      2*phase w*(prop B (w.map k)*curr B (w.map k)+numer B (w.map k)) := by
  rw [right_maurer_coefficient]
  have hm : ∀ x∈(w.map k).reverse,B x x=0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact hn i hi
  have hh := cayley_maurer_root_defect B hsymm
    (w:=(w.map k).reverse) (by simpa using ho) hm (proper_reverse B hr)
  rw [total_reverse,prop_reverse,curr_reverse,numer_reverse] at hh
  rw [hh]
  ring

theorem right_maurer_divergence_zero (B : V →ₗ[K] V →ₗ[K] K)
    (hsymm : ∀ v w,B v w=B w v) (k : ℕ → V) (w : List ℕ)
    (hn : ∀ i∈w,B (k i) (k i)=0) (hr : OddReg B (w.map k)) :
    (Maurer.J (U B k) (Uinv B k) (fun i => B (total (w.map k)) (k i))).coeff w=0 := by
  rw [right_maurer_coefficient]
  have hm : ∀ x∈(w.map k).reverse,B x x=0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact hn i hi
  have hh := B_total_lvec B hsymm hm (OddReg.reverse B hr)
  rw [total_reverse] at hh
  rw [hh,mul_zero]

end

end YMEYM.PureYMDR20261018.CayleySeries
