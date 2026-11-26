import YMEYM.CayleyJetRecursion
import YMEYM.CayleyRootPole

/-!
# All-length collinear-split interpolation for the actual amplitude

Local repaired continuation; fresh verification is recorded in verification.json.
The interpolation does not assume cyclicity, an amplitude identity, or either
endpoint amplitude's vanishing.

The principal result is `amplitude_interpolation`. It leaves the actual endpoint
amplitudes on the right. `equal_split_reduction` removes the non-root endpoint
using the accepted recursive single-soft theorem. The remaining root-zero
endpoint is not asserted to vanish in this file. See README.md and the linked
derivation for the remaining rerooting obligation.
-/
namespace YMEYM.CayleyCollinearInterpolation
set_option autoImplicit false

noncomputable section
open CayleyTrees ChiralSoftRegular CayleyTwoJet CayleyJetRecursion

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A label separates the distinguished soft position from hard momentum data.
The recursive lists still retain all positions when two hard momenta coincide. -/
abbrev Label := Option (ι → PowerSeries K)

def soft (Q : ι → K) (z : K) : ι → PowerSeries K :=
  fun i => PowerSeries.X * PowerSeries.C (z*Q i)

def parent (Q : ι → K) : ι → PowerSeries K := soft Q 1

def momentum (Q : ι → K) : Label (K:=K) (ι:=ι) → K → ι → LaurentSeries K
  | none,z => lift (soft Q z)
  | some h,_ => lift h

def endpoint : Label (K:=K) (ι:=ι) → ι → K
  | none => 0
  | some h => atZero h

def hardWord (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) := l :: (M ++ [r])

def word (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) : List (Label (K:=K) (ι:=ι)) :=
  (hardWord l M r).map some ++ [none]

def leftWord (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) :
    List (Label (K:=K) (ι:=ι)) := (l::M).map some

def rightWord (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) :
    List (Label (K:=K) (ι:=ι)) := (M++[r]).map some

def leftPartition (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) := [leftWord l M,[some r],[none]]

def rightPartition (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) := [[some l],rightWord M r,[none]]

/-- Denominator-only domain for the recursive proof. The first two conditions
exclude the full left/right denominators: those denominators are allowed to
have order one. The last condition removes exactly the two exceptional root
partitions before requiring units for their children and descendants. -/
structure SafeRootChannels (G : Matrix ι ι K) (l : ι → PowerSeries K)
    (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) : Prop where
  left : IntervalUnits G endpoint (leftWord l M) ((leftWord l M).length-2)
  right : IntervalUnits G endpoint (rightWord M r) ((rightWord M r).length-2)
  other : ∀ p ∈ oddSplits (word l M r),
    p ≠ leftPartition l M r → p ≠ rightPartition l M r →
    ∀ b ∈ p, IntervalUnits G endpoint b b.length

/-- Actual Cayley amplitude with the SECOND soft leg as amputated root. -/
def family (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) (z : K) : LaurentSeries K :=
  amplitude (metric G)
    (((word l M r).map (fun a => momentum Q a z)) ++ [lift (soft Q (1-z))])

theorem lift_soft (Q : ι → K) (z : K) :
    lift (soft Q z) = constant z • lift (parent Q) := by
  funext i
  change inclusion (PowerSeries.X*PowerSeries.C (z*Q i)) =
    constant z * inclusion (PowerSeries.X*PowerSeries.C (1*Q i))
  simp only [constant,RingHom.comp_apply,one_mul,map_mul]
  ring

theorem family_physical (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) (z : K) :
    family G Q l M r z = amplitude (metric G)
      (((hardWord l M r) ++ [soft Q z,soft Q (1-z)]).map lift) := by
  simp [family,word,momentum,List.map_map,Function.comp_def,List.append_assoc]

theorem family_numer (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K))
    (r : ι → PowerSeries K) (z : K) :
    family G Q l M r z =
      numer (metric G) ((word l M r).map (fun a => momentum Q a z)) := by
  simp [family,amplitude]

theorem momentum_jet (Q : ι → K) (a : Label (K:=K) (ι:=ι)) (i : ι) :
    RegularJet (fun z => momentum Q a z i) (endpoint a i) := by
  cases a with
  | none => exact regularJet_soft (Q i)
  | some h => exact regularJet_series (h i)

def equalSoft (Q : ι → K) : ι → PowerSeries K :=
  fun i => PowerSeries.X * PowerSeries.C (Q i/2)

theorem family_equal_split [CharZero K] (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K) :
    family G Q l M r (1/2) = amplitude (metric G)
      (((hardWord l M r) ++ [equalSoft Q,equalSoft Q]).map lift) := by
  rw [family_physical]
  have hh : (1-(1/2:K))=1/2 := by norm_num
  have hs : soft Q (1/2)=equalSoft Q := by
    funext i
    simp [soft,equalSoft,div_eq_mul_inv,mul_comm]
  rw [hh,hs]

theorem null_lift (G : Matrix ι ι K) (H : List (ι → PowerSeries K))
    (hn : ∀ h ∈ H, seriesMetric G h h=0) :
    ∀ v ∈ H.map lift, metric G v v=0 := by
  intro v hv
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hv
  rw [metric_lift,hn h hh,map_zero]

theorem conservation_lift (H : List (ι → PowerSeries K)) (P : ι → PowerSeries K)
    (hc : H.sum+P=0) : total (H.map lift)+lift P=0 := by
  rw [total,lift_sum]
  funext i
  change inclusion (H.sum i)+inclusion (P i)=0
  have hi : H.sum i+P i=0 := congrFun hc i
  rw [← map_add,hi,map_zero]

theorem parent_null (G : Matrix ι ι K) (Q : ι → K)
    (hQ : Matrix.toBilin' G Q Q=0) :
    metric G (lift (parent Q)) (lift (parent Q))=0 := by
  let cQ : ι → PowerSeries K := fun i => PowerSeries.C (Q i)
  have hc : seriesMetric G cQ cQ=0 := by
    calc
      seriesMetric G cQ cQ = PowerSeries.C (Matrix.toBilin' G Q Q) := by
        simp [seriesMetric,cQ,Matrix.toBilin'_apply]
      _ = 0 := by rw [hQ,map_zero]
  have hp : parent Q = (PowerSeries.X : PowerSeries K) • cQ := by
    funext i
    simp [parent,soft,cQ,smul_eq_mul]
  rw [metric_lift]
  simp only [hp,map_smul,LinearMap.smul_apply,smul_eq_mul,hc,mul_zero,map_zero]

/-- The actual first two coefficients are affine in the split parameter.
Only endpoint hard legs need be null for this INTERPOLATION statement; the
full all-hard-null condition is used when applying Adler at the endpoints. -/
theorem amplitude_affine_jet (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (hM : 2 ≤ M.length)
    (hcons : total ((hardWord l M r).map lift) + lift (parent Q) = 0)
    (hl : metric G (lift l) (lift l)=0)
    (hr : metric G (lift r) (lift r)=0)
    (hP : metric G (lift (parent Q)) (lift (parent Q))=0)
    (hDL : prop (metric G) ((l::M).map lift) ≠ 0)
    (hDR : prop (metric G) ((M++[r]).map lift) ≠ 0)
    (hch : SafeRootChannels G l M r) :
    AffineJet (family G Q l M r) := by
  have hcl : total ((l::M).map lift)+lift r+lift (parent Q)=0 := by
    simpa [hardWord,total,List.sum_append,add_assoc] using hcons
  have hcr : lift l+total ((M++[r]).map lift)+lift (parent Q)=0 := by
    simpa [hardWord,total] using hcons
  have hln : ((l::M).map lift).length ≠ 1 := by
    simp only [List.length_map,List.length_cons]
    omega
  have hrn : ((M++[r]).map lift).length ≠ 1 := by
    simp only [List.length_map,List.length_append,List.length_cons,List.length_nil]
    omega
  have hleft := numerator_jet G (momentum Q) endpoint (momentum_jet Q)
    (leftWord l M) hch.left
  have hright := numerator_jet G (momentum Q) endpoint (momentum_jet Q)
    (rightWord M r) hch.right
  obtain ⟨bL,cL,hleft⟩ := hleft
  obtain ⟨bR,cR,hright⟩ := hright
  obtain ⟨AL,hAL,_,_⟩ := hleft 0
  obtain ⟨AR,hAR,_,_⟩ := hright 0
  have hAL' : inclusion AL = numer (metric G) ((l::M).map lift) := by
    simpa [leftWord,momentum,List.map_map,Function.comp_def] using hAL
  have hAR' : inclusion AR = numer (metric G) ((M++[r]).map lift) := by
    simpa [rightWord,momentum,List.map_map,Function.comp_def] using hAR
  have hterm : ∀ p ∈ oddSplits (word l M r), AffineJet
      (fun z => CayleySingleSoft.term (metric G)
        (p.map (List.map (fun a => momentum Q a z)))) := by
    intro p hp
    by_cases hL : p=leftPartition l M r
    · subst p
      apply (affineJet_weight AL 1 (-1)).congr
      intro z
      have hc := CayleyRootPole.left_root_term (metric G) ((l::M).map lift)
        (lift r) (lift (parent Q)) (constant z) hln hcl hr hP hDL
      simp only [leftPartition,leftWord,List.map_cons,List.map_nil,List.map_map,
        Function.comp_def,momentum]
      rw [lift_soft]
      change constant (1 + z * (-1)) * inclusion AL =
        CayleySingleSoft.term (metric G)
          [((l::M).map lift),[lift r],[constant z • lift (parent Q)]]
      rw [hc,← hAL']
      congr 1
      rw [mul_neg_one,← sub_eq_add_neg,map_sub,map_one]
    by_cases hR : p=rightPartition l M r
    · subst p
      apply (affineJet_weight AR 0 1).congr
      intro z
      have hc := CayleyRootPole.right_root_term (metric G) (lift l) ((M++[r]).map lift)
        (lift (parent Q)) (constant z) hrn hcr hl hP hDR
      simp only [rightPartition,rightWord,List.map_cons,List.map_nil,List.map_map,
        Function.comp_def,momentum]
      rw [lift_soft]
      change constant (0 + z * 1) * inclusion AR =
        CayleySingleSoft.term (metric G)
          [[lift l],((M++[r]).map lift),[constant z • lift (parent Q)]]
      rw [hc,← hAR']
      simp
    · apply RegularJet.affine
      apply term_jet G (momentum Q) endpoint (momentum_jet Q)
      intro b hb
      exact current_jet G (momentum Q) endpoint (momentum_jet Q) b
        (hch.other p hp hL hR b hb)
  have hs := affineJet_sum (oddSplits (word l M r)) _ hterm
  change AffineJet (fun z : K => family G Q l M r z)
  simpa only [family_numer,numer_eq,oddSplits_map,List.map_map,
    CayleySingleSoft.term,Function.comp_def] using hs

/-- Main delivered theorem: actual all-length amplitude interpolation modulo X².
In particular, this proves regularity of the complete sum after handling its
order-one propagators. No endpoint amplitude has been assumed to vanish. -/
theorem amplitude_interpolation (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (hM : 2 ≤ M.length)
    (hcons : total ((hardWord l M r).map lift) + lift (parent Q) = 0)
    (hl : metric G (lift l) (lift l)=0)
    (hr : metric G (lift r) (lift r)=0)
    (hP : metric G (lift (parent Q)) (lift (parent Q))=0)
    (hDL : prop (metric G) ((l::M).map lift) ≠ 0)
    (hDR : prop (metric G) ((M++[r]).map lift) ≠ 0)
    (hch : SafeRootChannels G l M r) (z : K) :
    ∃ E : PowerSeries K,
      family G Q l M r z -
        (constant (1-z)*family G Q l M r 0 + constant z*family G Q l M r 1) =
          inclusion (PowerSeries.X^2*E) :=
  (amplitude_affine_jet G Q l M r hM hcons hl hr hP hDL hDR hch).interpolation z

/-- Single-soft endpoint in the Laurent FIELD, not specialization at X=0. -/
theorem family_zero (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (heven : (hardWord l M r).length%2=0)
    (hnull : ∀ v ∈ (hardWord l M r).map lift, metric G v v=0)
    (hreg : CayleySingleSoft.Reg (metric G) (((hardWord l M r).map lift) ++ [0])) :
    family G Q l M r 0=0 := by
  have ho : ((((hardWord l M r).map lift) ++ 0::[]).length)%2=1 := by
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  have hn := CayleySingleSoft.numer_soft (B:=metric G)
    ((hardWord l M r).map lift) [] (by simpa using hnull) hreg ho
  have hn' : numer (metric G) (((hardWord l M r).map lift) ++ [0])=0 := by
    simpa only [List.length_map,heven,show (0:ℕ)≠1 by decide,if_false] using hn
  have hs : soft Q 0 = 0 := by
    funext i
    simp [soft]
  have hl : lift (0 : ι → PowerSeries K) = 0 := by
    funext i
    exact map_zero inclusion
  simpa [family_numer,word,momentum,List.map_map,Function.comp_def,hs,hl] using hn'

/-- Strongest supplied equal-split reduction. The only amplitude still on the
right is the actual root-zero endpoint. Its vanishing is not a hypothesis. -/
theorem equal_split_reduction [CharZero K] (G : Matrix ι ι K) (Q : ι → K)
    (l : ι → PowerSeries K) (M : List (ι → PowerSeries K)) (r : ι → PowerSeries K)
    (hM : 2 ≤ M.length) (heven : (hardWord l M r).length%2=0)
    (hcons : total ((hardWord l M r).map lift) + lift (parent Q) = 0)
    (hnull : ∀ v ∈ (hardWord l M r).map lift, metric G v v=0)
    (hP : metric G (lift (parent Q)) (lift (parent Q))=0)
    (hDL : prop (metric G) ((l::M).map lift) ≠ 0)
    (hDR : prop (metric G) ((M++[r]).map lift) ≠ 0)
    (hch : SafeRootChannels G l M r)
    (hreg : CayleySingleSoft.Reg (metric G) (((hardWord l M r).map lift) ++ [0])) :
    ∃ E : PowerSeries K,
      family G Q l M r (1/2) - (1/2 : LaurentSeries K)*family G Q l M r 1 =
        inclusion (PowerSeries.X^2*E) := by
  have hl := hnull (lift l) (by simp [hardWord])
  have hr := hnull (lift r) (by simp [hardWord])
  obtain ⟨E,hE⟩ := amplitude_interpolation G Q l M r hM hcons hl hr hP hDL hDR hch (1/2)
  rw [family_zero G Q l M r heven hnull hreg] at hE
  refine ⟨E,?_⟩
  simpa only [mul_zero,zero_add,map_div₀,map_one,map_ofNat] using hE

end
end YMEYM.CayleyCollinearInterpolation
