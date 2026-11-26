import YMEYM.CayleyReroot
import YMEYM.ActualVectorCyclic283YM

/-! Actual Cayley rerooting, expressed on a complete conserved word.
This transports the original numerator, not a target amplitude assumption.
No inverse of a vanishing channel is introduced in this transport. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureDRTransport20261018
noncomputable section
open TensorGenerators275
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def cayleyAmp (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (W : List ℕ) : K :=
  CayleyTrees.numer B (W.dropLast.map k)

theorem cayleyAmp_rotate_one (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (W : List ℕ)
    (heven : W.length%2=0) (hc : (W.map k).sum=0) :
    cayleyAmp B k (W.rotate 1)=cayleyAmp B k W := by
  cases W with
  | nil => rfl
  | cons a v =>
    induction v using List.reverseRecOn with
    | nil => simp at heven
    | append_singleton u z _ =>
      have hu : (u.map k).length%2=0 := by
        simp only [List.length_cons,List.length_append,List.length_nil] at heven
        simpa only [List.length_map] using (show u.length%2=0 by omega)
      have hsum : k a+(u.map k).sum+k z=0 := by
        simpa only [mom,List.map_cons,List.map_append,List.map_singleton,
          List.sum_cons,List.sum_append,List.sum_singleton,List.map_nil,List.sum_nil,add_zero,add_assoc] using hc
      have hz : k z= -(k a+(u.map k).sum) :=
        eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hsum)
      rw [List.rotate_cons_succ,List.rotate_zero]
      change cayleyAmp B k ((u++[z])++[a])=cayleyAmp B k ((a::u)++[z])
      simp only [cayleyAmp,List.dropLast_concat,List.map_append,List.map_singleton,
        List.map_cons]
      rw [hz]
      exact (CayleyReroot.numer_reroot B (k a) (u.map k) hu).symm

theorem cayleyAmp_rotate (B : V →ₗ[K] V →ₗ[K] K) (k : ℕ → V) (W : List ℕ)
    (heven : W.length%2=0) (hc : (W.map k).sum=0) (n : ℕ) :
    cayleyAmp B k (W.rotate n)=cayleyAmp B k W := by
  induction n with
  | zero => simp only [List.rotate_zero]
  | succ n ih =>
    have hn := cayleyAmp_rotate_one B k (W.rotate n)
      (by simpa only [List.length_rotate] using heven)
      (((List.rotate_perm W n).map k).sum_eq.trans hc)
    rw [List.rotate_rotate] at hn
    exact hn.trans ih

end
end YMEYM.PureDRTransport20261018
