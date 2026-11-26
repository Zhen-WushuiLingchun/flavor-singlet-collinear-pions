import YMEYM.ChiralAction

/-! Four positive cyclic gaps without the odd-gap restriction of the
source-action marks. Values attached to positions may repeat. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace YMEYM.CyclicGradient103
noncomputable section
open ChiralAction

variable (n : ℕ) [NeZero n]

def positiveMarks : Finset (Tup n) := Finset.univ.filter fun p =>
  gap n p.1 p.2.1 + gap n p.2.1 p.2.2.1 +
    gap n p.2.2.1 p.2.2.2 + gap n p.2.2.2 p.1 = n ∧
  0 < gap n p.1 p.2.1 ∧ 0 < gap n p.2.1 p.2.2.1 ∧
    0 < gap n p.2.2.1 p.2.2.2 ∧ 0 < gap n p.2.2.2 p.1

def sortedMarks : Finset (Tup n) := (positiveMarks n).filter (inc n)

theorem mem_positiveMarks_iff (a b c d : Fin n) :
    (a, b, c, d) ∈ positiveMarks n ↔
    gap n a b + gap n b c + gap n c d + gap n d a = n ∧
    0 < gap n a b ∧ 0 < gap n b c ∧
      0 < gap n c d ∧ 0 < gap n d a := by
  simp only [positiveMarks, Finset.mem_filter, Finset.mem_univ, true_and]

theorem rotate_mem_positiveMarks {p : Tup n}
    (hp : p ∈ positiveMarks n) : rot n p ∈ positiveMarks n := by
  obtain ⟨a, b, c, d⟩ := p
  show (b, c, d, a) ∈ positiveMarks n
  rw [mem_positiveMarks_iff] at hp ⊢
  obtain ⟨hs, h1, h2, h3, h4⟩ := hp
  exact ⟨by omega, h2, h3, h4, h1⟩

theorem rotate_four (p : Tup n) : rot n (rot n (rot n (rot n p))) = p := by
  obtain ⟨a, b, c, d⟩ := p
  rfl

theorem sum_rotate {M : Type*} [AddCommMonoid M] (F : Tup n → M) :
    ∑ p ∈ positiveMarks n, F (rot n p) =
      ∑ p ∈ positiveMarks n, F p :=
  Finset.sum_nbij' (rot n) (fun p => rot n (rot n (rot n p)))
    (fun _ hp => rotate_mem_positiveMarks n hp)
    (fun _ hp => rotate_mem_positiveMarks n
      (rotate_mem_positiveMarks n (rotate_mem_positiveMarks n hp)))
    (fun p _ => rotate_four n p) (fun p _ => rotate_four n p)
    (fun _ _ => rfl)

theorem sorted_rotation_cases {p : Tup n} (hp : p ∈ positiveMarks n) :
    (inc n p ∧ ¬ inc n (rot n p) ∧ ¬ inc n (rot n (rot n p)) ∧
        ¬ inc n (rot n (rot n (rot n p)))) ∨
    (¬ inc n p ∧ inc n (rot n p) ∧ ¬ inc n (rot n (rot n p)) ∧
        ¬ inc n (rot n (rot n (rot n p)))) ∨
    (¬ inc n p ∧ ¬ inc n (rot n p) ∧ inc n (rot n (rot n p)) ∧
        ¬ inc n (rot n (rot n (rot n p)))) ∨
    (¬ inc n p ∧ ¬ inc n (rot n p) ∧ ¬ inc n (rot n (rot n p)) ∧
        inc n (rot n (rot n (rot n p)))) := by
  obtain ⟨a, b, c, d⟩ := p
  rw [mem_positiveMarks_iff] at hp
  obtain ⟨hs, h1, h2, h3, h4⟩ := hp
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [inc, rot, Fin.lt_def]
  simp only [gap_eq] at hs h1 h2 h3 h4
  split_ifs at hs h1 h2 h3 h4 <;> omega

theorem sum_positiveMarks_eq_four_sorted
    {R : Type*} [CommSemiring R] (G : Tup n → R)
    (hG : ∀ p, G (rot n p) = G p) :
    ∑ p ∈ positiveMarks n, G p =
      4 * ∑ p ∈ sortedMarks n, G p := by
  classical
  have key : ∀ p ∈ positiveMarks n, G p =
      (if inc n p then G p else 0) +
      (if inc n (rot n p) then G (rot n p) else 0) +
      (if inc n (rot n (rot n p)) then G (rot n (rot n p)) else 0) +
      (if inc n (rot n (rot n (rot n p))) then G (rot n (rot n (rot n p))) else 0) := by
    intro p hp
    simp only [hG]
    rcases sorted_rotation_cases n hp with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
      simp [h0, h1, h2, h3]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 := sum_rotate n (fun q => if inc n q then G q else 0)
  have e2 := sum_rotate n (fun q => if inc n (rot n q) then G (rot n q) else 0)
  have e3 := sum_rotate n (fun q =>
    if inc n (rot n (rot n q)) then G (rot n (rot n q)) else 0)
  rw [e3, e2, e1, sortedMarks, Finset.sum_filter]
  ring

end
end YMEYM.CyclicGradient103
