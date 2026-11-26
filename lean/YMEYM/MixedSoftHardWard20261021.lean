import YMEYM.MixedSoftWordWard20261021
import YMEYM.ActionArcList20261016
import YMEYM.ActualPlanarBG20261015
import YMEYM.ArcWordVertex20261015
import YMEYM.K5Words20261018
import YMEYM.MinkowskiMomentCurve20261016
import YMEYM.PairVertexDictionary20261021
import YMEYM.PureCayleyKernelBridge20261018
import YMEYM.PureL6RerootPhysical20261019

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/extensions/actual-mixed-generic-soft-20261021/MixedSoftHardWard20261021.lean`.
Original SHA-256 `ddee303dcaf7b113b85bab9b7c4a1eaa8540a530029bcd9b63ec3e380554f466`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

set_option backward.isDefEq.respectTransparency false

namespace YMEYM.ActualMixedGenericSoft20261021

open K5RetainedReference20261018
open MinkowskiMomentCurve20261016 (V4 B)
open ActionArcList20261016 (metric)
open ArcWordVertex20261015 ActualPlanarBG20261015 PureCayleyKernelBridge20261018
open OppositeQuartetPairRemoval20261021

noncomputable section

open scoped Classical BigOperators

variable {h : ℕ}

theorem word_soft_root_Ward (q : Fin 4→Token ℕ→ℂ) (w : List (Token ℕ)) (r : Token ℕ)
    (hnd : w.Nodup) (hx : r∈w) (hroot : tokenVector q r=0)
    (hn : ∀x∈w,B (tokenVector q x) (tokenVector q x)=0)
    (hc : blockMomentum q w=0) (hl : 3≤(w.erase r).length) (ho : (w.erase r).length%2=1)
    (hr : ∀s m,3 ≤ m → m < (w.erase r).length → m%2=1 →
      B (blockMomentum q (((w.erase r).rotate s).take m))
        (blockMomentum q (((w.erase r).rotate s).take m))≠0) :
    actualAmputatedTreeSum metric Complex.I (1/2) (1/3) q (quadraticInverse metric q) w.dropLast=0 := by
  obtain ⟨U,V,rfl⟩:=List.mem_iff_append.mp hx
  have hnot : r∉U:=by
    intro hm
    exact (List.nodup_append.mp hnd).2.2 r hm r List.mem_cons_self rfl
  have hbody : (U++r::V).erase r=U++V:=by rw [List.erase_append_right _ hnot,List.erase_cons_head]
  have hrot : (U++r::V)~r((V++U)++[r]) := by
    refine ⟨(U++[r]).length,?_⟩
    have he : U++r::V=(U++[r])++V:=by simp
    rw [he,List.rotate_append_length_eq]
    simp [List.append_assoc]
  have hcons : blockMomentum q (V++U)=0:=by
    have hp:=hrot.perm
    have heq : blockMomentum q ((V++U)++[r])=blockMomentum q (U++r::V):=by
      ext μ
      exact ((hp.symm.map (q μ)).sum_eq)
    have he : blockMomentum q ((V++U)++[r])=blockMomentum q (V++U)+tokenVector q r:=by
      ext μ;simp [blockMomentum,tokenVector,add_assoc]
    rw [he,hroot,add_zero,hc] at heq
    exact heq
  have hlen : (V++U).length=((U++r::V).erase r).length:=by simp [hbody,Nat.add_comm]
  have hz : actualAmputatedTreeSum metric Complex.I (1/2) (1/3) q
      (quadraticInverse metric q) (V++U)=0:=by
    apply word_cyclic_root_Ward q (V++U) (by rwa [hlen]) (by rwa [hlen])
    · intro x hx
      apply hn x
      rcases List.mem_append.mp hx with hV|hU
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hV)
      · exact List.mem_append_left _ hU
    · exact hcons
    · intro s m h3 hlt hodd
      have HB:=hr (U.length+s) m h3 (by rwa [←hlen]) hodd
      rw [hbody,←List.rotate_rotate,List.rotate_append_length_eq] at HB
      exact HB
  rw [PureL6Reroot20261019.actual_quadratic_cyclic metric Complex.I (1/2) (1/3) q
    (U++r::V) ((V++U)++[r]) (by simp) hc hrot]
  simpa using hz

end

end YMEYM.ActualMixedGenericSoft20261021

