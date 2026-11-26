import YMEYM.ChiralDegree
import YMEYM.DiskSource
import YMEYM.QTDSQuarticTreeSum237

namespace PionProjection.HiddenZeros

open YMEYM YMEYM.CayleyTrees YMEYM.QTDSQuarticTreeSum237

private theorem regular_block_norm
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) {w u : List V} (reg : DiskSource.RegularWord B w)
    (sub : u <:+: w) (three : 3 ≤ u.length) (proper : u.length + 2 ≤ w.length)
    (odd : u.length % 2 = 1) : prop B u ≠ 0 := by
  obtain ⟨left, right, parts⟩ := sub
  have extract : DiskSource.subBlock w left.length u.length = u := by
    rw [← parts, DiskSource.subBlock, List.append_assoc, List.drop_left, List.take_left]
  have len : w.length = left.length + u.length + right.length := by
    rw [← parts]; simp only [List.length_append]
  have good := reg left.length u.length three proper odd (by omega)
  rwa [extract] at good

/-- A source cut has at least four nonempty branches. Consequently its currents
only sample proper subwords, even if a channel of length `w.length - 1` vanishes. -/
theorem sourceSum_on_proper_channels
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι K) (im : K) (w : List (ι → K)) (P : ι → K)
    (symm : g.IsSymm) (unit : im ^ 2 = -1) (mass : ∀ x ∈ w, Matrix.toBilin' g x x = 0)
    (regular : ∀ j < w.length, DiskSource.RegularWord (Matrix.toBilin' g) (w.rotate j))
    (a : ℕ) (parity : a < 2) :
    ChiralAction.treeSum (Matrix.toBilin' g) P w =
      quarticSourceTreeSum (Matrix.toBilin' g) P
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).1)
        (fun x => (QTDSQuarticAction238.quarticCurrents g im x).2) a w := by
  rw [finite_source_words (Matrix.toBilin' g) P w a parity]
  unfold quarticSourceTreeSum
  congr 1
  refine List.map_congr_left fun j hj => ?_
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have blocks := (ChiralAction.mem_srcSplits_iff.mp hp).1
  congr 1
  apply polProd_congr
  intro b hb
  have sub : b <:+: w.rotate j := blocks ▸ List.infix_of_mem_flatten hb
  have bound := ChiralDegree.source_block_length hp hb
  have same := QTDSQuarticAction238.quarticCurrents_eq symm unit b
    (fun x hx => mass x (List.mem_rotate.mp (sub.sublist.subset hx)))
    (fun u hu length odd => regular_block_norm _ (regular j (List.mem_range.mp hj))
      (hu.trans sub) length (by have := hu.sublist.length_le; omega) odd)
    b (List.infix_refl b)
  exact ⟨(congrArg Prod.fst same).symm, (congrArg Prod.snd same).symm⟩

end PionProjection.HiddenZeros
