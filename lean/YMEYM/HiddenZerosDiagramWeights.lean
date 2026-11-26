import YMEYM.HiddenZerosActualDiagrams

namespace PionProjection.HiddenZeros.Spine
open YMEYM QTDSQuarticTreeSum237
open scoped Classical BigOperators
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def forestWeight (B : LinearMap.BilinForm K V) (P : V) (b : Bool) (f : List (Tree V)) : K :=
  wVertex (f.map fun t => 2 * B (momentum id t) P) (altPattern b f.length) *
    branchProduct (weight id (ordinaryVertexWeight B)) (altPattern b f.length) f

theorem forest_rotate_one (B : LinearMap.BilinForm K V) (P : V) (b : Bool)
    (f : List (Tree V)) (he : f.length % 2 = 0) :
    forestWeight B P (!b) (f.rotate 1) = forestWeight B P b f := by
  have bit : altBit b 1 = !b := rfl
  have pos := altPattern_rotate b he 1
  rw [bit] at pos
  unfold forestWeight
  rw [List.length_rotate,← pos, List.map_rotate, wVertex_rotate _ _ (by simp [length_altPattern])]
  congr 1
  unfold branchProduct
  rw [zipWith_rotate _ _ _ (length_altPattern ..).symm, (List.rotate_perm _ _).prod_eq]

def startPol (tipPol : Bool) (j : ℕ) := if j%2 = 0 then tipPol else !tipPol

theorem presented_weight (B : LinearMap.BilinForm K V) (P i : V) (b : Bool) (w : List V)
    (d : Diagram V) (hv : Valid w d) :
    forestWeight B P (startPol b (d.cut.presentation i).1) (d.forest i) =
      Diagram.sourceWeight B P b i d := by
  let t := (d.mark i).erase
  have shape := cut_shape hv i
  have even : (t :: d.branches).length % 2 = 0 := by
    have := hv.2.1; simp only [List.length_cons]; omega
  change _ = forestWeight B P (d.branchPol b) (t :: d.branches)
  unfold Diagram.forest Cut.presentation
  split
  next h =>
    have ez : d.cut.before = [] := List.isEmpty_iff.mp h
    simp [Diagram.branchPol,startPol,ez,t]
  next h =>
    have bp : startPol b (1 + d.cut.afterMark.length) = !(d.branchPol b) := by
      have pair := shape.2.2.1
      unfold Diagram.branchPol startPol
      split <;> split <;> simp_all <;> omega
    rw [bp]
    simpa [t,List.rotate_cons_succ] using forest_rotate_one B P (d.branchPol b) (t :: d.branches) even

/-- The local marked-branch normalization uses the number of preceding leaves,
so substituting a three-leg vertex changes its tip polarity only for the middle slot. -/
theorem branchPol_cons (c : Corner (Tree V)) (d : Diagram V) (b : Bool) :
    (Diagram.mk (c :: d.path) d.branches).branchPol b = d.branchPol (c.childPol b) := by
  cases c with
  | left m r => simp [Diagram.branchPol,Diagram.cut,Corner.before,Corner.childPol] <;> rfl
  | middle l r =>
    have hl := word_length_odd l
    simp only [Diagram.branchPol,Diagram.cut,beforePath_cons,Corner.before,Corner.childPol,List.length_append]
    by_cases he : (beforePath d.path).length % 2 = 0
    · have hn : ((beforePath d.path).length + l.word.length) % 2 ≠ 0 := by omega
      simp [he,hn]
    · have hn : ((beforePath d.path).length + l.word.length) % 2 = 0 := by omega
      simp [he,hn]
  | right l m =>
    have hl := word_length_odd l
    have hm := word_length_odd m
    simp only [Diagram.branchPol,Diagram.cut,beforePath_cons,Corner.before,Corner.childPol,List.length_append]
    have h : ((beforePath d.path).length + (l.word.length + m.word.length)) % 2 = (beforePath d.path).length % 2 := by omega
    rw [h] <;> rfl

theorem tip_polarity (p : List (Corner (Tree V))) (b : Bool) :
    finalPol p (if (beforePath p).length % 2 = 0 then b else !b) = b := by
  induction p generalizing b with
  | nil => simp [finalPol,beforePath]
  | cons c p ih =>
    have eq := branchPol_cons c (⟨p,[]⟩ : Diagram V) b
    change (if (beforePath (c::p)).length % 2 = 0 then b else !b) =
      (if (beforePath p).length % 2 = 0 then c.childPol b else !(c.childPol b)) at eq
    rw [eq]
    change c.childPol (finalPol p _) = b
    rw [ih]
    cases c <;> simp [Corner.childPol]

/-- A single incident-vertex contraction preserves the source and all ancestor
vertices. The scalar factor is exactly the weight of the detached subtree. -/
theorem shrink_weight (B : LinearMap.BilinForm K V) (P i : V)
    (b : Bool) (c : Corner (Tree V)) (d : Diagram V) :
    Diagram.sourceWeight B P b i ⟨c :: d.path,d.branches⟩ =
      weight id (ordinaryVertexWeight B) (c.childPol b) (graft c (.leaf i)) *
      Diagram.sourceWeight B P (c.childPol b) (momentum id (graft c (.leaf i))) d := by
  let old := graft c (.leaf i)
  let x := momentum id old
  let sb := d.branchPol (c.childPol b)
  let W := weight id (ordinaryVertexWeight B)
  have htip : finalPol d.path sb = c.childPol b := tip_polarity d.path _
  have mom : momentum id old = momentum id (.leaf x) := by simp [momentum,Tree.word,x]
  have factor : W (finalPol d.path sb) old = W (c.childPol b) old * W (finalPol d.path sb) (.leaf x) := by
    rw [htip]; simp [W,weight]
  have step := attach_substitution id (ordinaryVertexWeight B) d.path sb old (.leaf x)
    (W (c.childPol b) old) mom factor
  have len := length_altPattern sb (d.branches.length+1)
  obtain ⟨q,qs,eq⟩ := List.exists_cons_of_ne_nil (show altPattern sb (d.branches.length+1) ≠ [] by
    intro z; rw [z] at len; simp at len)
  have qeq : (altPattern sb (d.branches.length+1)).head? = some sb := by
    simp [altPattern,List.range_succ_eq_map,altBit]
  rw [eq] at qeq
  have : q=sb := by simpa using qeq
  subst q
  unfold Diagram.sourceWeight
  simp only [branchPol_cons,mark_erase,List.length_cons]
  change _ = W (c.childPol b) old * _
  change wVertex ((2*B (momentum id (attach d.path old)) P) :: _) (altPattern sb (d.branches.length+1)) *
      branchProduct W (altPattern sb (d.branches.length+1)) ((attach d.path old) :: d.branches) =
    W (c.childPol b) old *
      (wVertex ((2*B (momentum id (attach d.path (.leaf x))) P) :: _) (altPattern sb (d.branches.length+1)) *
        branchProduct W (altPattern sb (d.branches.length+1)) ((attach d.path (.leaf x)) :: d.branches))
  rw [step.1,eq]
  simp only [branchProduct,List.zipWith_cons_cons,List.prod_cons]
  have ws : W sb (attach d.path old) = W (c.childPol b) old * W sb (attach d.path (.leaf x)) := step.2
  rw [ws]
  ring

end
end PionProjection.HiddenZeros.Spine
