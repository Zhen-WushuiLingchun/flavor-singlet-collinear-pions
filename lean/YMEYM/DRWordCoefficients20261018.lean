import YMEYM.DRMaurerAlgebra20261018
import YMEYM.TensorWardYM282Sums

/-! Coefficient form of the MC master identities. Empty cuts are removed
only after their constants have been proved zero. Proper-word and root
equations remain separate; this layer contains no recursive target premise. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.Coefficients
open WordSeries Maurer TensorGenerators275 TensorWardYM282
variable {K σ : Type*} [Field K] [Fintype σ]

theorem conv_eq_endpoints (f g : Word → K) {w : Word} (hw : w≠[]) :
    WordSeries.conv f g w=f []*g w+f w*g []+sum2 w (fun a b => f a*g b) := by
  induction w generalizing f with
  | nil => exact (hw rfl).elim
  | cons i w ih =>
    by_cases hn : w=[]
    · subst w
      simp [WordSeries.conv,sum2_singleton]
    · rw [WordSeries.conv,ih (fun v => f (i::v)) hn,sum2_cons i hn]
      ring

theorem conv_eq_proper (f g : Series K) (hf : f.coeff []=0) (hg : g.coeff []=0)
    (w : Word) : (f*g).coeff w=sum2 w (fun a b => f.coeff a*g.coeff b) := by
  rw [coeff_mul]
  by_cases hw : w=[]
  · simp [hw,WordSeries.conv,sum2_nil,hf]
  · rw [conv_eq_endpoints _ _ hw,hf,hg,zero_mul,mul_zero,zero_add,zero_add]

theorem comm_eq_proper (f g : Series K) (hf : f.coeff []=0) (hg : g.coeff []=0)
    (w : Word) : (comm f g).coeff w=
      sum2 w (fun a b => f.coeff a*g.coeff b-g.coeff a*f.coeff b) := by
  rw [Maurer.comm,coeff_sub,conv_eq_proper f g hf hg,conv_eq_proper g f hg hf,←sum2_sub]

@[simp] theorem weight_nil (q : ℕ → K) : weight q []=0 := rfl
@[simp] theorem J_nil (U V : Series K) (q : ℕ → K) : (J U V q).coeff []=0 := by
  simp [J,coeff_mul,WordSeries.conv,diff,weight]
@[simp] theorem omega_nil (U V : Series K) (mark : ℕ → K) : (omega U V mark).coeff []=0 := by
  exact J_nil U V mark

theorem vector_pair (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (p q : ℕ → K) (w : Word) :
    weight p w^2*(J U V q).coeff w-weight q w*weight p w*(J U V p).coeff w =
      sum2 w (fun a b =>
        (weight p a*(J U V p).coeff a)*(J U V q).coeff b-
          (J U V q).coeff a*(weight p b*(J U V p).coeff b))+
      sum2 w (fun a b =>
        (J U V p).coeff a*(weight p b*(J U V q).coeff b)-
          (weight p a*(J U V q).coeff a)*(J U V p).coeff b) := by
  have h := congrArg (fun f : Series K => f.coeff w) (vector_master U V hUV hVU p q)
  rw [coeff_sub,coeff_add,comm_eq_proper,comm_eq_proper] at h
  · simp only [coeff_diff] at h
    linear_combination h
  · simp
  · simp
  · simp
  · simp

theorem scalar_pair (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (mark p : ℕ → K) (w : Word) :
    weight p w^2*(omega U V mark).coeff w-
      sum2 w (fun a b =>
        (J U V p).coeff a*(weight p b*(omega U V mark).coeff b)-
          (weight p a*(omega U V mark).coeff a)*(J U V p).coeff b) =
      weight mark w*weight p w*(J U V p).coeff w+
      sum2 w (fun a b =>
        (weight p a*(J U V p).coeff a)*(omega U V mark).coeff b-
          (omega U V mark).coeff a*(weight p b*(J U V p).coeff b)) := by
  have h := congrArg (fun f : Series K => f.coeff w) (scalar_master U V hUV hVU mark p)
  rw [coeff_sub,coeff_add,comm_eq_proper,comm_eq_proper] at h
  · simp only [coeff_diff] at h
    linear_combination h
  · simp
  · simp
  · simp
  · simp

theorem sum2_fintype (f : σ → Word → Word → K) (w : Word) :
    (∑ i,sum2 w (f i))=sum2 w (fun a b => ∑ i,f i a b) := by
  unfold sum2
  induction splits2 w with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

theorem sum2_weighted (g : σ → K) (f : σ → Word → Word → K) (w : Word) :
    (∑ i,g i*sum2 w (f i))=sum2 w (fun a b => ∑ i,g i*f i a b) := by
  calc
    _ = ∑ i,sum2 w (fun a b => g i*f i a b) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum2_map_hom (AddMonoidHom.mulLeft (g i)) w (f i)
    _ = _ := sum2_fintype _ w

def Avec (U V : Series K) (k : ℕ → σ → K) (w : Word) : σ → K :=
  fun mu => (J U V (fun i => k i mu)).coeff w
def Om (U V : Series K) (mark : ℕ → K) (w : Word) : K := (omega U V mark).coeff w
def divergence (U V : Series K) (g : σ → K) (k : ℕ → σ → K) (w : Word) : K :=
  ∑ mu,g mu*weight (fun i => k i mu) w*Avec U V k w mu
def mass (g : σ → K) (k : ℕ → σ → K) (w : Word) : K :=
  ∑ mu,g mu*weight (fun i => k i mu) w^2

/-- Metric-summed scalar equation with the full finite proper residual. -/
theorem scalar_full (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (g : σ → K) (k : ℕ → σ → K) (mark : ℕ → K) (w : Word) :
    mass g k w*Om U V mark w-
      sum2 w (fun a b => ∑ mu,g mu*(
        Avec U V k a mu*(weight (fun i => k i mu) b*Om U V mark b)-
          (weight (fun i => k i mu) a*Om U V mark a)*Avec U V k b mu)) =
      weight mark w*divergence U V g k w+
      sum2 w (fun a b => divergence U V g k a*Om U V mark b-
        Om U V mark a*divergence U V g k b) := by
  let p := fun mu i => k i mu
  let f := fun mu a b => Avec U V k a mu*(weight (p mu) b*Om U V mark b)-
    (weight (p mu) a*Om U V mark a)*Avec U V k b mu
  let r := fun mu a b => (weight (p mu) a*Avec U V k a mu)*Om U V mark b-
    Om U V mark a*(weight (p mu) b*Avec U V k b mu)
  have hmass : (∑ mu,g mu*(weight (p mu) w^2*Om U V mark w))=mass g k w*Om U V mark w := by
    rw [mass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro mu _
    ring
  have hmark : (∑ mu,g mu*(weight mark w*weight (p mu) w*Avec U V k w mu))=
      weight mark w*divergence U V g k w := by
    rw [divergence,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mu _
    ring
  have hr : ∀ a b,(∑ mu,g mu*r mu a b)=
      divergence U V g k a*Om U V mark b-Om U V mark a*divergence U V g k b := by
    intro a b
    simp only [r,divergence,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro mu _ <;> ring
  calc
    _ = ∑ mu,g mu*(weight (p mu) w^2*Om U V mark w-sum2 w (f mu)) := by
      simp only [mul_sub,Finset.sum_sub_distrib,hmass,sum2_weighted]
      simp only [f,p,mul_sub,Finset.sum_sub_distrib]
    _ = ∑ mu,g mu*(weight mark w*weight (p mu) w*Avec U V k w mu+sum2 w (r mu)) := by
      apply Finset.sum_congr rfl
      intro mu _
      congr 1
      exact scalar_pair U V hUV hVU mark (p mu) w
    _ = weight mark w*divergence U V g k w+
        sum2 w (fun a b => ∑ mu,g mu*r mu a b) := by
      simp only [mul_add,Finset.sum_add_distrib,hmark,sum2_weighted]
    _ = _ := by simp only [hr]

/-- Metric-summed vector equation, also retaining the root divergence. -/
theorem vector_full (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (g : σ → K) (k : ℕ → σ → K) (w : Word) (rho : σ) :
    mass g k w*Avec U V k w rho-weight (fun i => k i rho) w*divergence U V g k w =
      sum2 w (fun a b => divergence U V g k a*Avec U V k b rho-
        Avec U V k a rho*divergence U V g k b)+
      sum2 w (fun a b => ∑ mu,g mu*(
        Avec U V k a mu*(weight (fun i => k i mu) b*Avec U V k b rho)-
          (weight (fun i => k i mu) a*Avec U V k a rho)*Avec U V k b mu)) := by
  let p := fun mu i => k i mu
  let f := fun mu a b => (weight (p mu) a*Avec U V k a mu)*Avec U V k b rho-
    Avec U V k a rho*(weight (p mu) b*Avec U V k b mu)
  let r := fun mu a b => Avec U V k a mu*(weight (p mu) b*Avec U V k b rho)-
    (weight (p mu) a*Avec U V k a rho)*Avec U V k b mu
  have hmass : (∑ mu,g mu*(weight (p mu) w^2*Avec U V k w rho))=mass g k w*Avec U V k w rho := by
    rw [mass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro mu _
    ring
  have hdiv : (∑ mu,g mu*(weight (p rho) w*weight (p mu) w*Avec U V k w mu))=
      weight (p rho) w*divergence U V g k w := by
    rw [divergence,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mu _
    ring
  have hf : ∀ a b,(∑ mu,g mu*f mu a b)=
      divergence U V g k a*Avec U V k b rho-Avec U V k a rho*divergence U V g k b := by
    intro a b
    simp only [f,divergence,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro mu _ <;> ring
  calc
    _ = ∑ mu,g mu*(weight (p mu) w^2*Avec U V k w rho-
        weight (p rho) w*weight (p mu) w*Avec U V k w mu) := by
      simp only [mul_sub,Finset.sum_sub_distrib,hmass,hdiv]
      rfl
    _ = ∑ mu,g mu*(sum2 w (f mu)+sum2 w (r mu)) := by
      apply Finset.sum_congr rfl
      intro mu _
      congr 1
      exact vector_pair U V hUV hVU (p mu) (p rho) w
    _ = sum2 w (fun a b => ∑ mu,g mu*f mu a b)+
        sum2 w (fun a b => ∑ mu,g mu*r mu a b) := by
      simp only [mul_add,Finset.sum_add_distrib,sum2_weighted]
    _ = _ := by simp only [hf]; rfl

end YMEYM.PureYMDR20261018.Coefficients
