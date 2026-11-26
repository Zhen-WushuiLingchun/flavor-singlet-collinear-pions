import YMEYM.CayleyDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Explicit leading coefficients of affine-shift channels

Paper v1.14, the large-z argument preceding `eq:soft-degree-count`.
For a channel momentum U+z V the leading quadratic coefficient is exactly
g(V,V). Its nonvanishing proves both a nonzero rational denominator and
degree two. No Gram specialization, numerical sample or floating threshold
is used. Existence of a simultaneous generic conserved shift is separate.
-/

namespace YMEYM.AffineChannel

noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def constant (v : ι → K) : ι → RatFunc K := fun i => RatFunc.C (v i)

def momentum (u v : ι → K) : ι → RatFunc K :=
  constant u+(RatFunc.X : RatFunc K) • constant v

omit [Fintype ι] [DecidableEq ι] in
theorem linear_momentum (u v : ι → K) : CayleyDegree.LinearMomentum (momentum u v) := by
  intro i
  change (RatFunc.C (u i)+(RatFunc.X : RatFunc K)*RatFunc.C (v i)).intDegree ≤ 1
  apply CayleyDegree.add_degree_le (by norm_num)
  · simp
  · exact CayleyDegree.mul_degree_le (by norm_num : (0:ℤ) ≤ 1+0)
      (by simp) (by simp)

theorem metric_constant (G : Matrix ι ι K) (u v : ι → K) :
    CayleyDegree.metric G (constant u) (constant v) = RatFunc.C (Matrix.toBilin' G u v) := by
  simp [CayleyDegree.metric, Matrix.toBilin'_apply, constant]

/-- The exact channel polynomial, including both mixed terms for a general metric. -/
theorem norm_affine (G : Matrix ι ι K) (u v : ι → K) :
    CayleyDegree.metric G (momentum u v) (momentum u v) =
      RatFunc.C (Matrix.toBilin' G v v)*RatFunc.X^2+
      RatFunc.C (Matrix.toBilin' G u v+Matrix.toBilin' G v u)*RatFunc.X+
      RatFunc.C (Matrix.toBilin' G u u) := by
  unfold momentum
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, metric_constant, map_add]
  ring

theorem quadratic_degree (a b c : K) (ha : a ≠ 0) :
    (RatFunc.C a*RatFunc.X^2+RatFunc.C b*RatFunc.X+RatFunc.C c).intDegree = 2 := by
  have hd := Polynomial.natDegree_quadratic (b := b) (c := c) ha
  have he : RatFunc.C a*RatFunc.X^2+RatFunc.C b*RatFunc.X+RatFunc.C c =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.C a*Polynomial.X^2+
        Polynomial.C b*Polynomial.X+Polynomial.C c) := by simp
  rw [he, RatFunc.intDegree_polynomial, hd]
  norm_num

/-- The leading-coefficient criterion used by the recursive degree theorem. -/
theorem channel_degree (G : Matrix ι ι K) (u v : ι → K)
    (hv : Matrix.toBilin' G v v ≠ 0) :
    (CayleyDegree.metric G (momentum u v) (momentum u v)).intDegree = 2 := by
  rw [norm_affine]
  exact quadratic_degree _ _ _ hv

theorem channel_nonzero (G : Matrix ι ι K) (u v : ι → K)
    (hv : Matrix.toBilin' G v v ≠ 0) :
    CayleyDegree.metric G (momentum u v) (momentum u v) ≠ 0 := by
  intro hz
  have hd := channel_degree G u v hv
  simp [hz] at hd

/-- Each letter stores the constant and linear coefficient of its momentum. -/
def word (w : List ((ι → K) × (ι → K))) : List (ι → RatFunc K) :=
  w.map (fun uv => momentum uv.1 uv.2)

omit [Fintype ι] [DecidableEq ι] in
theorem sum_word (w : List ((ι → K) × (ι → K))) :
    (word w).sum = momentum (w.map Prod.fst).sum (w.map Prod.snd).sum := by
  induction w with
  | nil => ext i; simp [word, momentum, constant]
  | cons uv w ih =>
    change momentum uv.1 uv.2+(word w).sum = _
    rw [ih]
    ext i
    simp [momentum, constant, mul_add]
    ring

/-- A finite collection of explicit, nonzero leading channel norms. -/
def LeadingNorms (G : Matrix ι ι K) (w : List ((ι → K) × (ι → K))) (L : ℕ) : Prop :=
  ∀ b : List ((ι → K) × (ι → K)), b.Sublist w → 3 ≤ b.length → b.length ≤ L → Odd b.length →
    Matrix.toBilin' G (b.map Prod.snd).sum (b.map Prod.snd).sum ≠ 0

theorem leading_regular (G : Matrix ι ι K) (w : List ((ι → K) × (ι → K))) (L : ℕ)
    (h : LeadingNorms G w L) : CayleyDegree.LeadingRegular G (word w) L := by
  intro b hb h3 hL ho
  obtain ⟨c,hc,rfl⟩ := List.sublist_map_iff.mp hb
  have hn := h c hc (by simpa using h3) (by simpa using hL) (by simpa using ho)
  change (CayleyDegree.metric G (word c).sum (word c).sum).intDegree=2
  rw [sum_word]
  exact channel_degree G _ _ hn

/-- The all-length degree bound with its hypotheses expressed in original momenta. -/
theorem amputated_degree (G : Matrix ι ι K) (w : List ((ι → K) × (ι → K)))
    (h : LeadingNorms G w (w.length-2)) :
    (CayleyTrees.numer (CayleyDegree.metric G) (word w)).intDegree ≤ 2 := by
  apply CayleyDegree.numerator_degree
  · intro v hv
    obtain ⟨uv,_,rfl⟩ := List.mem_map.mp hv
    exact linear_momentum uv.1 uv.2
  · simpa [word] using leading_regular G w (w.length-2) h

end

end YMEYM.AffineChannel
