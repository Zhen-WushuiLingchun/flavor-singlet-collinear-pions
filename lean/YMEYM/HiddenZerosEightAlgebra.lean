import Mathlib.Tactic
namespace PionProjection.HiddenZeros.Eight
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2500000 in
theorem identities3
    (d03 d05 d13 d23 d63 d75 s02 s03 : K)
    (h03 : (d03) ≠ 0)
    (h05 : (d05) ≠ 0)
    (h13 : (d13) ≠ 0)
    (h23 : (d23) ≠ 0)
    (h63 : (d63) ≠ 0)
    (h65 : (-d13 + d63) ≠ 0)
    (h73 : (-d05 + d23) ≠ 0)
    (h75 : (d75) ≠ 0)
    :
    let j0 := (s02) / (d03)
    let j1 := (-d03 + d05 - d23 - s03) / (d13)
    let j2 := (0) / (d23)
    let j6 := (0) / (d63)
    let j7 := (-d05 + d23 + s02 + s03) / (-d05 + d23)
    let l0 := ((d03) * j0 + (0) * j1 + (d23 + s02 + s03) * j2 - (s02)) / (d05)
    let l6 := ((-d03 + d05 - d13 - d23 + d63 - s03) * j6 + (0) * j7 + (d03) * j0 - (s02)) / (-d13 + d63)
    let l7 := ((d75) * j7 + (d03 + d75) * j0 + (d75) * j1 - (d75 + s02)) / (d75)
    0 + 1 - j1 - j0 - j6 + j1 * j6 - j7 + l6 + l7 = 0 ∧
    0 + 1 - j2 - j1 - j0 + l0 - j7 + j2 * j7 + l7 = 0 ∧
    0 - j2 + l0 + j2 * j7 = 0 ∧
    0 - j6 + j1 * j6 + l6 = 0 := by
  dsimp only
  have nz03 := h03
  have nz05 := h05
  have nz13 := h13
  have nz23 := h23
  have nz63 := h63
  have nz65 := h65
  have nz73 := h73
  have nz75 := h75
  repeat' constructor
  all_goals field_simp [nz03, nz05, nz13, nz23, nz63, nz65, nz73, nz75] <;> ring

set_option maxHeartbeats 2500000 in
theorem identities4
    (d03 d05 d13 d23 s02 s03 s04 s13 s24 : K)
    (h03 : (d03) ≠ 0)
    (h05 : (d05) ≠ 0)
    (h13 : (d13) ≠ 0)
    (h23 : (d23) ≠ 0)
    (h73 : (-d05 + d23) ≠ 0)
    (h75 : (-d05) ≠ 0)
    :
    let j0 := (s02) / (d03)
    let j1 := (s13) / (d13)
    let j2 := (s24) / (d23)
    let j7 := (-d05 + d23 + s02 + s03 + s04) / (-d05 + d23)
    let l0 := ((d05 - d23 - s03 - s13 + s24) * j0 + (s04) * j1 + (d23 + s02 + s03 + s04) * j2 - (s02 + s04 + s24)) / (d05)
    let l7 := ((-d05 + s24) * j7 + (-d23 - s03 - s13 + s24) * j0 + (-d05 + s04) * j1 - (-d05 + s02 + s04 + s24)) / (-d05)
    0 + 1 - j2 - j1 - j0 + l0 - j7 + j2 * j7 + l7 = 0 := by
  dsimp only
  have nz03 := h03
  have nz05 := h05
  have nz13 := h13
  have nz23 := h23
  have nz73 := h73
  have nz75 := h75
  all_goals field_simp [nz03, nz05, nz13, nz23, nz73, nz75] <;> ring

end PionProjection.HiddenZeros.Eight
