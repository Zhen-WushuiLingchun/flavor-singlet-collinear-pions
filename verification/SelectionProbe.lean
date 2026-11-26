namespace SelectionProbe

def halveSteps (n : Nat) : Nat :=
  if h : n = 0 then 0 else 1 + halveSteps (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem halveSteps_zero : halveSteps 0 = 0 := by
  rw [halveSteps]
  rfl

unsafe def runtimeOnly : Nat := 4

end SelectionProbe
