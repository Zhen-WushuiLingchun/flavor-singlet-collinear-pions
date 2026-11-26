import YMEYM.CyclicMarkCoefficient103

/-! Exactly one of the four cyclic readings places position zero in the
last factor, with the left endpoint included and right excluded. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace YMEYM.CyclicGradient103
noncomputable section
open ChiralAction

variable (n : ℕ) [NeZero n]

def anchorLast (p : Tup n) : Prop :=
  (p.2.2.2 : ℕ) = 0 ∨
    (0 < (p.1 : ℕ) ∧ (p.1 : ℕ) < (p.2.2.2 : ℕ))

instance anchorLast_decidable : DecidablePred (anchorLast n) := by
  intro p
  unfold anchorLast
  infer_instance

def anchorMarks : Finset (Tup n) := (positiveMarks n).filter (anchorLast n)

theorem anchorLast_rotation_cases {p : Tup n} (hp : p ∈ positiveMarks n) :
    (anchorLast n p ∧ ¬ anchorLast n (rot n p) ∧
        ¬ anchorLast n (rot n (rot n p)) ∧
        ¬ anchorLast n (rot n (rot n (rot n p)))) ∨
    (¬ anchorLast n p ∧ anchorLast n (rot n p) ∧
        ¬ anchorLast n (rot n (rot n p)) ∧
        ¬ anchorLast n (rot n (rot n (rot n p)))) ∨
    (¬ anchorLast n p ∧ ¬ anchorLast n (rot n p) ∧
        anchorLast n (rot n (rot n p)) ∧
        ¬ anchorLast n (rot n (rot n (rot n p)))) ∨
    (¬ anchorLast n p ∧ ¬ anchorLast n (rot n p) ∧
        ¬ anchorLast n (rot n (rot n p)) ∧
        anchorLast n (rot n (rot n (rot n p)))) := by
  obtain ⟨a,b,c,d⟩ := p
  rw [mem_positiveMarks_iff] at hp
  obtain ⟨hs,h1,h2,h3,h4⟩ := hp
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [anchorLast, rot]
  simp only [gap_eq] at hs h1 h2 h3 h4
  split_ifs at hs h1 h2 h3 h4 <;> omega

theorem sum_positiveMarks_eq_four_anchor
    {R : Type*} [CommSemiring R] (G : Tup n → R)
    (hG : ∀ p, G (rot n p) = G p) :
    ∑ p ∈ positiveMarks n, G p =
      4 * ∑ p ∈ anchorMarks n, G p := by
  classical
  have key : ∀ p ∈ positiveMarks n, G p =
      (if anchorLast n p then G p else 0) +
      (if anchorLast n (rot n p) then G (rot n p) else 0) +
      (if anchorLast n (rot n (rot n p)) then G (rot n (rot n p)) else 0) +
      (if anchorLast n (rot n (rot n (rot n p))) then
        G (rot n (rot n (rot n p))) else 0) := by
    intro p hp
    simp only [hG]
    rcases anchorLast_rotation_cases n hp with
      ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ |
      ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ <;>
      simp [h0,h1,h2,h3]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 := sum_rotate n (fun q => if anchorLast n q then G q else 0)
  have e2 := sum_rotate n (fun q =>
    if anchorLast n (rot n q) then G (rot n q) else 0)
  have e3 := sum_rotate n (fun q =>
    if anchorLast n (rot n (rot n q)) then G (rot n (rot n q)) else 0)
  rw [e3,e2,e1,anchorMarks,Finset.sum_filter]
  ring

end
end YMEYM.CyclicGradient103
