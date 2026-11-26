import YMEYM.HiddenZerosFrozen

/-! Every cyclic subword is a prefix of a cyclic rotation. -/

set_option autoImplicit false

namespace PionProjection.HiddenZeros

def fixturePrefixes (r : ℕ) : List (List (Fin r)) :=
  (List.range r).flatMap fun j => (List.range (r + 1)).map fun k => (cyc r j).take k

theorem fixturePrefixes_spec {r : ℕ} {w : List (Fin r)} :
    w ∈ fixturePrefixes r ↔ ∃ j < r, w <:+: cyc r j := by
  constructor
  · intro h
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    exact ⟨j, List.mem_range.mp hj, (List.take_prefix _ _).isInfix⟩
  · rintro ⟨j, hj, a, b, hw⟩
    let k := (j + a.length) % r
    have hr : 0 < r := by omega
    have hk : k < r := Nat.mod_lt _ hr
    have hlen : (cyc r j).length = r := by simp [cyc]
    have hwlen : w.length < r + 1 := by
      rw [← hw, List.length_append, List.length_append] at hlen
      omega
    have hrot : cyc r k = (cyc r j).rotate a.length := by
      unfold cyc
      rw [List.rotate_rotate]
      simpa only [List.length_finRange, k] using
        List.rotate_mod (List.finRange r) (j + a.length)
    have hdecomp : cyc r j = a ++ (w ++ b) := by rw [← hw, List.append_assoc]
    have hword : cyc r k = (w ++ b) ++ a := by
      rw [hrot, hdecomp, List.rotate_eq_drop_append_take (by simp),
        List.drop_left' (by simp), List.take_left' (by simp)]
    apply List.mem_flatMap.mpr
    refine ⟨k, List.mem_range.mpr hk, List.mem_map.mpr ⟨w.length, List.mem_range.mpr hwlen, ?_⟩⟩
    rw [hword, List.append_assoc, List.take_left' (by simp)]

end PionProjection.HiddenZeros
