import YMEYM.DoubleSoftDomain
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Cast

/-! Transfer of the analytic recoil identities to the frozen formal power series. -/

set_option autoImplicit false
universe u v

namespace PionProjection.DoubleSoft

noncomputable section
open Filter YMEYM
open scoped BigOperators

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem taylor_congr {f g : 𝕜 → 𝕜} (h : f =ᶠ[nhds (0 : 𝕜)] g) :
    taylorSeries f = taylorSeries g := by
  ext n
  simp only [taylorSeries, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]

private theorem taylor_zero : taylorSeries (fun _ : 𝕜 => (0 : 𝕜)) = 0 := by
  ext n
  simp [taylorSeries]

private theorem taylor_add {f g : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    taylorSeries (fun ε => f ε + g ε) = taylorSeries f + taylorSeries g := by
  ext n
  simp only [taylorSeries, map_add, PowerSeries.coeff_mk]
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, mul_add]

private theorem taylor_mul_const (f : 𝕜 → 𝕜) (c : 𝕜) :
    taylorSeries (fun ε => f ε * c) = taylorSeries f * PowerSeries.C c := by
  ext n
  simp [taylorSeries, PowerSeries.coeff_mul_C, mul_assoc]

private theorem reciprocal_factorials (n i : ℕ) (hi : i ≤ n) :
    (n.factorial : 𝕜)⁻¹ * (n.choose i : 𝕜) =
      (i.factorial : 𝕜)⁻¹ * ((n - i).factorial : 𝕜)⁻¹ := by
  have hn : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.cast_choose 𝕜 hi]
  simp [div_eq_mul_inv, ← mul_assoc, hn, mul_inv_rev]
  exact mul_comm _ _

private theorem taylor_mul {f g : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    taylorSeries (fun ε => f ε * g ε) = taylorSeries f * taylorSeries g := by
  ext n
  simp only [taylorSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun x : ℕ × ℕ => ((x.1.factorial : 𝕜)⁻¹ * iteratedDeriv x.1 f 0) *
        ((x.2.factorial : 𝕜)⁻¹ * iteratedDeriv x.2 g 0)) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  calc
    _ = ((n.factorial : 𝕜)⁻¹ * (n.choose i : 𝕜)) * iteratedDeriv i f 0 *
        iteratedDeriv (n-i) g 0 := by ring
    _ = _ := by rw [reciprocal_factorials n i hle]; ring

private theorem taylor_finset_sum {α : Type*} (s : Finset α) (f : α → 𝕜 → 𝕜)
    (hf : ∀ a ∈ s, AnalyticAt 𝕜 (f a) 0) :
    taylorSeries (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, taylorSeries (f a) := by
  ext n
  simp only [taylorSeries, map_sum, PowerSeries.coeff_mk]
  rw [iteratedDeriv_fun_sum (fun a ha => (hf a ha).contDiffAt), Finset.mul_sum]

private theorem taylor_linear (c : 𝕜) :
    taylorSeries (fun ε => ε * c) = PowerSeries.X * PowerSeries.C c := by
  rw [taylor_mul_const]
  congr 1
  ext n
  simp only [taylorSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X,
    iteratedDeriv_fun_id_zero]
  split <;> simp_all

private theorem taylor_value {ι : Type*} (k : 𝕜 → ι → 𝕜) :
    ChiralSoftRegular.atZero (taylorVec k) = k 0 := by
  funext i
  change PowerSeries.constantCoeff (taylorSeries fun ε => k ε i) = k 0 i
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [taylorSeries]

private theorem list_sum_apply {A ι : Type*} [AddMonoid A] (L : List (ι → A)) (i : ι) :
    L.sum i = (L.map fun v : ι → A => v i).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.sum_cons, Pi.add_apply, ih]

private theorem taylor_list_sum {ι : Type*} (H : List (𝕜 → ι → 𝕜)) (i : ι)
    (h : ∀ k ∈ H, AnalyticAt 𝕜 (fun ε => k ε i) 0) :
    AnalyticAt 𝕜 (fun ε => (H.map fun k : 𝕜 → ι → 𝕜 => k ε i).sum) 0 ∧
    taylorSeries (fun ε => (H.map fun k : 𝕜 → ι → 𝕜 => k ε i).sum) =
      ((H.map taylorVec).sum) i := by
  induction H with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Pi.zero_apply]
    exact ⟨analyticAt_const, taylor_zero⟩
  | cons k T ih =>
    have hk := h k (by simp)
    obtain ⟨hT, hTS⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    refine ⟨hk.add hT, ?_⟩
    rw [taylor_add hk hT, hTS]
    rfl

private theorem taylor_metric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι 𝕜) (k : 𝕜 → ι → 𝕜)
    (hk : ∀ i, AnalyticAt 𝕜 (fun ε => k ε i) 0) :
    taylorSeries (fun ε => Matrix.toBilin' G (k ε) (k ε)) =
      ChiralSoftRegular.seriesMetric G (taylorVec k) (taylorVec k) := by
  let term (i j : ι) (ε : 𝕜) := k ε i * G i j * k ε j
  have hTerm (i j : ι) : AnalyticAt 𝕜 (term i j) 0 :=
    ((hk i).mul analyticAt_const).mul (hk j)
  have hRow (i : ι) : AnalyticAt 𝕜 (fun ε => ∑ j, term i j ε) 0 := by
    exact Finset.analyticAt_fun_sum Finset.univ (fun j _ => hTerm i j)
  simp only [ChiralSoftRegular.seriesMetric, Matrix.toBilin'_apply, Matrix.map_apply, taylorVec]
  change taylorSeries (fun ε => ∑ i, ∑ j, term i j ε) =
    ∑ i, ∑ j, taylorSeries (fun ε => k ε i) * PowerSeries.C (G i j) *
      taylorSeries (fun ε => k ε j)
  rw [taylor_finset_sum Finset.univ _ (fun i _ => hRow i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylor_finset_sum Finset.univ _ (fun j _ => hTerm i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hScaled : AnalyticAt 𝕜 (fun ε => k ε i * G i j) 0 :=
    (hk i).mul analyticAt_const
  change taylorSeries (fun ε => k ε i * G i j * k ε j) = _
  rw [taylor_mul hScaled (hk j), taylor_mul_const]

theorem a3Taylor : A3TaylorContract.{u, v} := by
  intro 𝕜 _ ι _ _ G p q kl kM kr hAnalytic hCons hNull hSymm hTwo hEven hp hq hGeneric
  let H := kl :: (kM ++ [kr])
  let l := taylorVec kl
  let M := kM.map taylorVec
  let r := taylorVec kr
  have hWord : CayleyCollinearInterpolation.hardWord l M r = H.map taylorVec := by
    simp [CayleyCollinearInterpolation.hardWord, H, l, M, r]
  have hFormal : (CayleyCollinearInterpolation.hardWord l M r).sum +
      CayleyCollinearInterpolation.parent p + CayleyCollinearInterpolation.parent q = 0 := by
    rw [hWord]
    funext i
    have hComp : (fun ε => (H.map fun k : 𝕜 → ι → 𝕜 => k ε i).sum + ε * (p + q) i)
        =ᶠ[nhds (0 : 𝕜)] (fun _ => 0) := by
      filter_upwards [hCons] with ε hε
      have hValue := congrFun hε i
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, list_sum_apply,
        List.map_map, Function.comp_def, H] using hValue
    obtain ⟨hSum, hTaylorSum⟩ := taylor_list_sum H i (fun k hk => hAnalytic k hk i)
    have hLin : AnalyticAt 𝕜 (fun ε : 𝕜 => ε * (p + q) i) 0 :=
      analyticAt_id.mul analyticAt_const
    have ht := taylor_congr hComp
    rw [taylor_add hSum hLin, hTaylorSum, taylor_linear, taylor_zero] at ht
    simpa [CayleyCollinearInterpolation.parent, CayleyCollinearInterpolation.soft,
      Pi.add_apply, map_add, mul_add, add_assoc] using ht
  have hEndpoint : ((CayleyCollinearInterpolation.hardWord l M r).map
      ChiralSoftRegular.atZero).sum = 0 := by
    rw [ChiralSoftRegular.zero_sum]
    funext i
    have h := congrArg (fun v : ι → PowerSeries 𝕜 => PowerSeries.constantCoeff (v i)) hFormal
    simpa [ChiralSoftRegular.atZero, CayleyCollinearInterpolation.parent,
      CayleyCollinearInterpolation.soft, Pi.add_apply] using h
  refine ⟨⟨hSymm, by simpa [M], by simpa [M], hFormal, ?_, hp, hq, ?_⟩, ?_⟩
  · rw [hWord]
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    have h := taylor_congr (hNull k hk)
    rw [taylor_metric G k (hAnalytic k hk), taylor_zero] at h
    exact h
  · exact (a3 𝕜 ι G (p + q) l M r (by simpa [M]) hEndpoint).mp hGeneric
  · intro k _
    exact taylor_value k

end
end PionProjection.DoubleSoft
