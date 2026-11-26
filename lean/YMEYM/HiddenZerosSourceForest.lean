import YMEYM.HiddenZerosOrdinaryEnumeration
import YMEYM.HiddenZerosMarkedCut
import YMEYM.ArcOddSplits20261015

namespace PionProjection.HiddenZeros.Spine
open YMEYM QTDSQuarticTreeSum237
open scoped Classical

/-- Ordered Cartesian product of the ordinary-tree buckets at the source. -/
def forests {A : Type*} : List (List A) → List (List (Tree A))
  | [] => [[]]
  | b :: bs => (ordinaryTrees b).flatMap fun t => (forests bs).map (t :: ·)

@[simp] theorem mem_forests {A : Type*} (f : List (Tree A)) (p : List (List A)) :
    f ∈ forests p ↔ f.map Tree.word = p := by
  induction p generalizing f with
  | nil => cases f <;> simp [forests]
  | cons b bs ih =>
    cases f with
    | nil => simp [forests]
    | cons t f =>
      simp [forests,List.mem_flatMap,List.mem_map,mem_ordinaryTrees,ih]

theorem forests_nodup {A : Type*} (p : List (List A)) : (forests p).Nodup := by
  induction p with
  | nil => simp [forests]
  | cons b bs ih =>
    rw [forests,List.nodup_flatMap]
    refine ⟨fun t _ => ih.map (by intro a b h; simpa using h), ?_⟩
    apply (ordinaryTrees_nodup b).imp
    intro i j hij
    apply List.disjoint_left.mpr
    intro f left right
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨b,_,h⟩ := List.mem_map.mp right
    exact hij (List.cons.inj h).1.symm

def branchProduct {A K : Type*} [CommMonoid K] (branch : Bool → A → K)
    (positive : List Bool) (f : List A) : K :=
  (List.zipWith (fun t b => branch b t) f positive).prod

theorem forests_sum {A K : Type*} [CommSemiring K] (W : Bool → Tree A → K)
    (p : List (List A)) (pos : List Bool) (len : pos.length = p.length) :
    ((forests p).map (branchProduct W pos)).sum =
    branchProduct (fun b w => ((ordinaryTrees w).map (W b)).sum) pos p := by
  induction p generalizing pos with
  | nil => simp_all [forests,branchProduct]
  | cons x xs ih =>
    obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil (show pos ≠ [] by intro e; simp [e] at len)
    simp only [List.length_cons,Nat.succ.injEq] at len
    have each (t : Tree A) : (((forests xs).map (t :: ·)).map (branchProduct W (b :: bs))).sum =
        W b t * ((forests xs).map (branchProduct W bs)).sum := by
      simp [List.map_map,Function.comp_def,branchProduct,List.sum_map_mul_left]
      rfl
    simp only [forests, YMEYM.ArcOddSplits20261015.sum_map_flatMap,each,List.sum_map_mul_right,ih bs len]
    rfl

theorem branches_actual {K A ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι K) (symm : g.IsSymm) (im : K) (phase : im^2 = -1)
    (k : A → ι → K) (p : List (List A)) (pos : List Bool) (len : pos.length = p.length) :
    ((forests p).map (branchProduct (weight k (ordinaryVertexWeight (Matrix.toBilin' g))) pos)).sum =
      polProd (fun w : List A => (QTDSQuarticAction238.quarticCurrents g im (w.map k)).1)
        (fun w => (QTDSQuarticAction238.quarticCurrents g im (w.map k)).2) p pos := by
  rw [forests_sum _ _ _ len]
  simp only [ordinaryTrees_weight_eq_current g symm im phase k, branchProduct,polProd]
  rfl

end PionProjection.HiddenZeros.Spine
