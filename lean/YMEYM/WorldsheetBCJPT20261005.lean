import YMEYM.WorldsheetPTBoundary20261005

/-! All lengths, literal cyclic denominators and positional weighted insertion.
No integrated BCJ identity, disk period, or BG cancellation is a hypothesis. -/

namespace YMEYM.WorldsheetBCJPT20261005

set_option autoImplicit false
set_option maxHeartbeats 4000000
open YMEYM.WorldsheetPTBoundary20261005
noncomputable section

def positionalCuts {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([],[])]
  | b :: bs => ([],b::bs) :: (positionalCuts bs).map (fun p => (b::p.1,p.2))

theorem positionalCuts_spec {ι : Type*} (W : List ι) (p : List ι × List ι)
    (hp : p ∈ positionalCuts W) : p.1 ++ p.2 = W := by
  induction W generalizing p with
  | nil =>
    have h : p = ([],[]) := by simpa [positionalCuts] using hp
    subst p
    rfl
  | cons b bs ih =>
    simp only [positionalCuts, List.mem_cons, List.mem_map] at hp
    rcases hp with h | ⟨q,hq,rfl⟩
    · subst p; rfl
    · simpa using congrArg (List.cons b) (ih q hq)

def lastAt {ι : Type*} (first : ι) : List ι → ι
  | [] => first
  | b :: bs => lastAt b bs

def nextAt {ι : Type*} (last : ι) : List ι → ι
  | [] => last
  | b :: _ => b

theorem lastAt_mem {ι : Type*} (first : ι) (W : List ι) : lastAt first W ∈ first::W := by
  induction W generalizing first with
  | nil => simp [lastAt]
  | cons b bs ih => exact List.mem_cons_of_mem first (ih b)

theorem nextAt_mem {ι : Type*} (last : ι) (W : List ι) : nextAt last W ∈ W++[last] := by
  cases W <;> simp [nextAt]

theorem lastAt_map {ι κ : Type*} (z : ι → κ) (first : ι) (W : List ι) :
    lastAt (z first) (W.map z) = z (lastAt first W) := by
  induction W generalizing first with
  | nil => rfl
  | cons b bs ih => simpa only [List.map_cons, lastAt] using ih b

section Ring
variable {K : Type*} [CommRing K]

theorem closedTail_prefix (first current : K) (L R : List K) :
    closedTail first current (L++R) = chainTail current L * closedTail first (lastAt current L) R := by
  induction L generalizing current with
  | nil => simp [chainTail,lastAt]
  | cons b bs ih => simp only [List.cons_append,closedTail,chainTail,lastAt,ih]; ring

end Ring

section Field
variable {K : Type*} [Field K]

theorem closedTail_ne_zero_of_nodup (first current : K) (T : List K)
    (hnd : (current::T).Nodup) (hfirst : first ∉ current::T) : closedTail first current T ≠ 0 := by
  induction T generalizing current with
  | nil =>
    apply sub_ne_zero.mpr
    intro h
    subst current
    exact hfirst (List.mem_cons_self)
  | cons b bs ih =>
    apply mul_ne_zero
    · apply sub_ne_zero.mpr
      intro h
      subst b
      exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self)
    · exact ih b (List.nodup_cons.mp hnd).2
        (fun h => hfirst (List.mem_cons_of_mem current h))

theorem cyclicDen_ne_zero_of_nodup (first second : K) (T : List K)
    (hnd : (first::second::T).Nodup) : cyclicDen (first::second::T) ≠ 0 := by
  rw [cyclicDen,closedTail]
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro h
    subst second
    exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self)
  · exact closedTail_ne_zero_of_nodup first second T
      (List.nodup_cons.mp hnd).2 (List.nodup_cons.mp hnd).1

theorem reciprocal_edge_insertion (p x y : K) (hpx : x-p ≠ 0) (hxy : x-y ≠ 0)
    (hpy : p-y ≠ 0) :
    (p-x)⁻¹*(x-y)⁻¹ = (p-y)⁻¹*((x-y)⁻¹-(x-p)⁻¹) := by
  have hpx' : p-x ≠ 0 := by exact sub_ne_zero.mpr (sub_ne_zero.mp hpx).symm
  field_simp
  ring

/-- One actual insertion in a cyclic denominator, with its derived minus sign. -/
theorem literalPT_insert_prefix (first x y : K) (L R : List K)
    (hbase : cyclicDen (first::(L++y::R)) ≠ 0)
    (hxp : x-lastAt first L ≠ 0) (hxy : x-y ≠ 0) :
    literalPT (first::(L++x::y::R)) =
      literalPT (first::(L++y::R))*((x-y)⁻¹-(x-lastAt first L)⁻¹) := by
  have he : lastAt first L-y ≠ 0 := by
    change closedTail first first (L++y::R) ≠ 0 at hbase
    rw [closedTail_prefix,closedTail] at hbase
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hbase).2).1
  simp only [literalPT,cyclicDen,closedTail_prefix,closedTail,mul_inv_rev]
  have h := congrArg (fun v => (closedTail first y R)⁻¹*(chainTail first L)⁻¹*v)
    (reciprocal_edge_insertion _ _ _ hxp hxy he)
  convert h using 1 <;> ring

def edgeWeightedSum {ι : Type*} (w g : ι → K) (c : K) (current : ι) (M : List ι) (last : ι) : K :=
  ((positionalCuts M).map (fun p =>
    (c+(p.1.map w).sum)*(g (nextAt last p.2)-g (lastAt current p.1)))).sum

theorem edgeWeightedSum_telescope {ι : Type*} (w g : ι → K) (c : K)
    (current last : ι) (M : List ι) :
    edgeWeightedSum w g c current M last =
      (c+(M.map w).sum)*g last-c*g current-(M.map (fun i => w i*g i)).sum := by
  induction M generalizing c current with
  | nil => simp [edgeWeightedSum,positionalCuts,nextAt,lastAt]; ring
  | cons b bs ih =>
    have he : edgeWeightedSum w g c current (b::bs) last =
        c*(g b-g current)+edgeWeightedSum w g (c+w b) b bs last := by
      simp only [edgeWeightedSum,positionalCuts,List.map_cons,List.sum_cons,List.map_map,
        nextAt,lastAt,List.map_nil,List.sum_nil,add_zero,Function.comp_def]
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      ring
    rw [he,ih]
    simp only [List.map_cons,List.sum_cons]
    ring

def hardWord {ι : Type*} (first : ι) (M : List ι) (last : ι) : List ι := first::(M++[last])

def insertionSum {ι : Type*} (z w : ι → K) (x : K) (first : ι) (M : List ι) (last : ι) : K :=
  ((positionalCuts M).map (fun p =>
    (w first+(p.1.map w).sum)*
      literalPT (z first::(p.1.map z++x::(p.2.map z++[z last]))))).sum

theorem literalPT_insert_cut {ι : Type*} (z : ι → K) (x : K) (first last : ι)
    (M : List ι) (p : List ι × List ι) (hp : p ∈ positionalCuts M)
    (hbase : cyclicDen ((hardWord first M last).map z) ≠ 0)
    (hx : ∀ i ∈ hardWord first M last, x-z i ≠ 0) :
    literalPT (z first::(p.1.map z++x::(p.2.map z++[z last]))) =
      literalPT ((hardWord first M last).map z)*
        ((x-z (nextAt last p.2))⁻¹-(x-z (lastAt first p.1))⁻¹) := by
  have hsplit := positionalCuts_spec M p hp
  have hprev : lastAt first p.1 ∈ hardWord first M last := by
    have h := lastAt_mem first p.1
    rw [← hsplit]
    simp only [hardWord,List.mem_cons,List.mem_append] at ⊢
    simp only [List.mem_cons] at h
    tauto
  have hnext : nextAt last p.2 ∈ hardWord first M last := by
    have h := nextAt_mem last p.2
    rw [← hsplit]
    simp only [hardWord,List.mem_cons,List.mem_append] at ⊢
    simp only [List.mem_append,List.mem_singleton] at h
    tauto
  have hb : cyclicDen (z first::(p.1.map z++(p.2.map z++[z last]))) ≠ 0 := by
    simpa [hardWord,← hsplit,List.map_append,List.append_assoc] using hbase
  have hw : (hardWord first M last).map z = z first::(p.1.map z++(p.2.map z++[z last])) := by
    simp [hardWord,← hsplit,List.map_append,List.append_assoc]
  rw [hw]
  cases hR : p.2 with
  | nil =>
    simpa only [hR,List.map_nil,List.nil_append,nextAt,lastAt_map] using
      literalPT_insert_prefix (z first) x (z last) (p.1.map z) []
        (by simpa only [hR,List.map_nil,List.nil_append] using hb)
        (by simpa only [lastAt_map] using hx _ hprev)
        (by simpa only [hR,nextAt] using hx _ hnext)
  | cons b bs =>
    simpa only [hR,List.map_cons,List.cons_append,nextAt,lastAt_map] using
      literalPT_insert_prefix (z first) x (z b) (p.1.map z) (bs.map z++[z last])
        (by simpa only [hR,List.map_cons,List.cons_append] using hb)
        (by simpa only [lastAt_map] using hx _ hprev)
        (by simpa only [hR,nextAt] using hx _ hnext)

/-- Arbitrary lengths, actual cyclic PT factors, and a single conserved row. -/
theorem insertionSum_eq_negative_logDerivative {ι : Type*} (z w : ι → K)
    (x : K) (first last : ι) (M : List ι)
    (hbase : cyclicDen ((hardWord first M last).map z) ≠ 0)
    (hx : ∀ i ∈ hardWord first M last, x-z i ≠ 0)
    (hrow : ((hardWord first M last).map w).sum = 0) :
    insertionSum z w x first M last =
      -literalPT ((hardWord first M last).map z)*
        ((hardWord first M last).map (fun i => w i/(x-z i))).sum := by
  have hf : insertionSum z w x first M last =
      literalPT ((hardWord first M last).map z)*
        edgeWeightedSum w (fun i => (x-z i)⁻¹) (w first) first M last := by
    unfold insertionSum edgeWeightedSum
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [literalPT_insert_cut z x first last M p hp hbase hx]
    ring
  rw [hf,edgeWeightedSum_telescope]
  simp only [hardWord,List.map_cons,List.map_append,List.map_nil,
    List.sum_cons,List.sum_append,List.sum_nil] at hrow ⊢
  rw [show w first+(M.map w).sum = -w last by linear_combination hrow]
  simp only [div_eq_mul_inv]
  ring

end Field
end
end YMEYM.WorldsheetBCJPT20261005
