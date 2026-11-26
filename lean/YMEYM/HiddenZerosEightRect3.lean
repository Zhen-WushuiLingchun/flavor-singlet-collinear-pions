import YMEYM.HiddenZerosEightGroups
import YMEYM.HiddenZerosEightBounds
import YMEYM.HiddenZerosEightAlgebra

namespace PionProjection.HiddenZeros.Eight
open YMEYM

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

theorem rect3 {K : Type*} [Field K] [CharZero K] (s : Fin 8 → Fin 8 → K)
    (hs : IsTable 8 s) (hr : Regular 8 s) (rect : Rectangle 8 s 0 3) : F 8 s = 0 := by
  have hs10 := hs.1 (1:Fin 8) 0
  have hs20 := hs.1 (2:Fin 8) 0
  have hs21 := hs.1 (2:Fin 8) 1
  have hs30 := hs.1 (3:Fin 8) 0
  have hs31 := hs.1 (3:Fin 8) 1
  have hs32 := hs.1 (3:Fin 8) 2
  have hs40 := hs.1 (4:Fin 8) 0
  have hs41 := hs.1 (4:Fin 8) 1
  have hs42 := hs.1 (4:Fin 8) 2
  have hs43 := hs.1 (4:Fin 8) 3
  have hs50 := hs.1 (5:Fin 8) 0
  have hs51 := hs.1 (5:Fin 8) 1
  have hs52 := hs.1 (5:Fin 8) 2
  have hs53 := hs.1 (5:Fin 8) 3
  have hs54 := hs.1 (5:Fin 8) 4
  have hs60 := hs.1 (6:Fin 8) 0
  have hs61 := hs.1 (6:Fin 8) 1
  have hs62 := hs.1 (6:Fin 8) 2
  have hs63 := hs.1 (6:Fin 8) 3
  have hs64 := hs.1 (6:Fin 8) 4
  have hs65 := hs.1 (6:Fin 8) 5
  have hs70 := hs.1 (7:Fin 8) 0
  have hs71 := hs.1 (7:Fin 8) 1
  have hs72 := hs.1 (7:Fin 8) 2
  have hs73 := hs.1 (7:Fin 8) 3
  have hs74 := hs.1 (7:Fin 8) 4
  have hs75 := hs.1 (7:Fin 8) 5
  have hs76 := hs.1 (7:Fin 8) 6
  have hz04 : s 0 4 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have hz05 : s 0 5 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have hz06 : s 0 6 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have hz14 : s 1 4 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have hz15 : s 1 5 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have hz16 : s 1 6 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have hz24 : s 2 4 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have hz25 : s 2 5 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have hz26 : s 2 6 = 0 := rect.2 _ _ (by unfold inArc; decide) (by unfold inArc; decide)
  have t0 : charge 8 s 0 = 0 := rect.1 _ (by unfold inArc; decide)
  have row0 : (s 0 1) + (s 0 2) + (s 0 3) + (s 0 7) = 0 := by
    have z := t0
    simp only [charge_eight, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26, zero_add, add_zero] at z
    linear_combination -z
  have t1 : charge 8 s 1 = 0 := rect.1 _ (by unfold inArc; decide)
  have row1 : (s 0 1) + (s 1 2) + (s 1 3) + (s 1 7) = 0 := by
    have z := t1
    simp only [charge_eight, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26, zero_add, add_zero] at z
    linear_combination -z
  have t2 : charge 8 s 2 = 0 := rect.1 _ (by unfold inArc; decide)
  have row2 : (s 0 2) + (s 1 2) + (s 2 3) + (s 2 7) = 0 := by
    have z := t2
    simp only [charge_eight, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26, zero_add, add_zero] at z
    linear_combination -z
  let d03 := mass (form 8 s) [leg K 8 0, leg K 8 1, leg K 8 2]
  let d05 := mass (form 8 s) [leg K 8 0, leg K 8 1, leg K 8 2, leg K 8 3, leg K 8 4]
  let d13 := mass (form 8 s) [leg K 8 1, leg K 8 2, leg K 8 3]
  let d23 := mass (form 8 s) [leg K 8 2, leg K 8 3, leg K 8 4]
  let d63 := mass (form 8 s) [leg K 8 6, leg K 8 7, leg K 8 0]
  let d75 := mass (form 8 s) [leg K 8 7, leg K 8 0, leg K 8 1, leg K 8 2, leg K 8 3]
  have m012 : mass (form 8 s) [leg K 8 0, leg K 8 1, leg K 8 2] = d03 := by
    rfl
  have m02 : mass (form 8 s) [leg K 8 0, leg K 8 2] = (s 0 2) := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m01234 : mass (form 8 s) [leg K 8 0, leg K 8 1, leg K 8 2, leg K 8 3, leg K 8 4] = d05 := by
    rfl
  have m024 : mass (form 8 s) [leg K 8 0, leg K 8 2, leg K 8 4] = (s 0 2) := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m0124 : mass (form 8 s) [leg K 8 0, leg K 8 1, leg K 8 2, leg K 8 4] = d03 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m04 : mass (form 8 s) [leg K 8 0, leg K 8 4] = 0 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m0234 : mass (form 8 s) [leg K 8 0, leg K 8 2, leg K 8 3, leg K 8 4] = d23 + (s 0 2) + (s 0 3) := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m123 : mass (form 8 s) [leg K 8 1, leg K 8 2, leg K 8 3] = d13 := by
    rfl
  have m13 : mass (form 8 s) [leg K 8 1, leg K 8 3] = -d03 + d05 - d23 - (s 0 3) := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m234 : mass (form 8 s) [leg K 8 2, leg K 8 3, leg K 8 4] = d23 := by
    rfl
  have m24 : mass (form 8 s) [leg K 8 2, leg K 8 4] = 0 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m670 : mass (form 8 s) [leg K 8 6, leg K 8 7, leg K 8 0] = d63 := by
    rfl
  have m60 : mass (form 8 s) [leg K 8 6, leg K 8 0] = 0 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m67012 : mass (form 8 s) [leg K 8 6, leg K 8 7, leg K 8 0, leg K 8 1, leg K 8 2] = -d13 + d63 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    linear_combination (1) * row1 + (1) * row2
  have m602 : mass (form 8 s) [leg K 8 6, leg K 8 0, leg K 8 2] = (s 0 2) := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m6702 : mass (form 8 s) [leg K 8 6, leg K 8 7, leg K 8 0, leg K 8 2] = -d03 + d05 - d13 - d23 + d63 - (s 0 3) := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    linear_combination (1) * row2
  have m62 : mass (form 8 s) [leg K 8 6, leg K 8 2] = 0 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m6012 : mass (form 8 s) [leg K 8 6, leg K 8 0, leg K 8 1, leg K 8 2] = d03 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    ring
  have m701 : mass (form 8 s) [leg K 8 7, leg K 8 0, leg K 8 1] = -d05 + d23 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    linear_combination (1) * row0 + (1) * row1
  have m71 : mass (form 8 s) [leg K 8 7, leg K 8 1] = -d05 + d23 + (s 0 2) + (s 0 3) := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    linear_combination (1) * row1
  have m70123 : mass (form 8 s) [leg K 8 7, leg K 8 0, leg K 8 1, leg K 8 2, leg K 8 3] = d75 := by
    rfl
  have m713 : mass (form 8 s) [leg K 8 7, leg K 8 1, leg K 8 3] = d75 + (s 0 2) := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    linear_combination (-1) * row0 + (-1) * row2
  have m7013 : mass (form 8 s) [leg K 8 7, leg K 8 0, leg K 8 1, leg K 8 3] = d75 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    linear_combination (-1) * row2
  have m73 : mass (form 8 s) [leg K 8 7, leg K 8 3] = d03 + d75 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    linear_combination (-1) * row0 + (-1) * row1 + (-1) * row2
  have m7123 : mass (form 8 s) [leg K 8 7, leg K 8 1, leg K 8 2, leg K 8 3] = d75 := by
    simp only [d03, d05, d13, d23, d63, d75, mass, List.sum_cons, List.sum_nil, add_zero, map_add, LinearMap.add_apply, form_leg, hs.2, hs10, hs20, hs21, hs30, hs31, hs32, hs40, hs41, hs42, hs43, hs50, hs51, hs52, hs53, hs54, hs60, hs61, hs62, hs63, hs64, hs65, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hz04, hz05, hz06, hz14, hz15, hz16, hz24, hz25, hz26]
    linear_combination (-1) * row0
  have reg03 : mass (form 8 s) [leg K 8 0, leg K 8 1, leg K 8 2] ≠ 0 := regularChannel s hr 0 3 (by decide) (by decide)
  rw [m012] at reg03
  have reg05 : mass (form 8 s) [leg K 8 0, leg K 8 1, leg K 8 2, leg K 8 3, leg K 8 4] ≠ 0 := regularChannel s hr 0 5 (by decide) (by decide)
  rw [m01234] at reg05
  have reg13 : mass (form 8 s) [leg K 8 1, leg K 8 2, leg K 8 3] ≠ 0 := regularChannel s hr 1 3 (by decide) (by decide)
  rw [m123] at reg13
  have reg23 : mass (form 8 s) [leg K 8 2, leg K 8 3, leg K 8 4] ≠ 0 := regularChannel s hr 2 3 (by decide) (by decide)
  rw [m234] at reg23
  have reg63 : mass (form 8 s) [leg K 8 6, leg K 8 7, leg K 8 0] ≠ 0 := regularChannel s hr 6 3 (by decide) (by decide)
  rw [m670] at reg63
  have reg65 : mass (form 8 s) [leg K 8 6, leg K 8 7, leg K 8 0, leg K 8 1, leg K 8 2] ≠ 0 := regularChannel s hr 6 5 (by decide) (by decide)
  rw [m67012] at reg65
  have reg73 : mass (form 8 s) [leg K 8 7, leg K 8 0, leg K 8 1] ≠ 0 := regularChannel s hr 7 3 (by decide) (by decide)
  rw [m701] at reg73
  have reg75 : mass (form 8 s) [leg K 8 7, leg K 8 0, leg K 8 1, leg K 8 2, leg K 8 3] ≠ 0 := regularChannel s hr 7 5 (by decide) (by decide)
  rw [m70123] at reg75
  have j0 : (triples (form 8 s) (leg K 8)) 0 = ((s 0 2)) / (d03) := by
    simp only [triples, Fin.reduceAdd, j3_mass, m02, m012]
  have j1 : (triples (form 8 s) (leg K 8)) 1 = (-d03 + d05 - d23 - (s 0 3)) / (d13) := by
    simp only [triples, Fin.reduceAdd, j3_mass, m13, m123]
  have j2 : (triples (form 8 s) (leg K 8)) 2 = (0) / (d23) := by
    simp only [triples, Fin.reduceAdd, j3_mass, m24, m234]
  have j6 : (triples (form 8 s) (leg K 8)) 6 = (0) / (d63) := by
    simp only [triples, Fin.reduceAdd, j3_mass, m60, m670]
  have j7 : (triples (form 8 s) (leg K 8)) 7 = (-d05 + d23 + (s 0 2) + (s 0 3)) / (-d05 + d23) := by
    simp only [triples, Fin.reduceAdd, j3_mass, m71, m701]
  have l0 : (quints (form 8 s) (leg K 8)) 0 = ((d03) * ((triples (form 8 s) (leg K 8)) 0) + (0) * ((triples (form 8 s) (leg K 8)) 1) + (d23 + (s 0 2) + (s 0 3)) * ((triples (form 8 s) (leg K 8)) 2) - ((s 0 2))) / (d05) := by
    simp only [quints, triples, Fin.reduceAdd, j5_expansion, m0124, m04, m0234, m024, m01234]
  have l6 : (quints (form 8 s) (leg K 8)) 6 = ((-d03 + d05 - d13 - d23 + d63 - (s 0 3)) * ((triples (form 8 s) (leg K 8)) 6) + (0) * ((triples (form 8 s) (leg K 8)) 7) + (d03) * ((triples (form 8 s) (leg K 8)) 0) - ((s 0 2))) / (-d13 + d63) := by
    simp only [quints, triples, Fin.reduceAdd, j5_expansion, m6702, m62, m6012, m602, m67012]
  have l7 : (quints (form 8 s) (leg K 8)) 7 = ((d75) * ((triples (form 8 s) (leg K 8)) 7) + (d03 + d75) * ((triples (form 8 s) (leg K 8)) 0) + (d75) * ((triples (form 8 s) (leg K 8)) 1) - (d75 + (s 0 2))) / (d75) := by
    simp only [quints, triples, Fin.reduceAdd, j5_expansion, m7013, m73, m7123, m713, m70123]
  have cert := identities3 d03 d05 d13 d23 d63 d75 (s 0 2) (s 0 3) reg03 reg05 reg13 reg23 reg63 reg65 reg73 reg75
  have check : 0 + 1 - (triples (form 8 s) (leg K 8)) 1 - (triples (form 8 s) (leg K 8)) 0 - (triples (form 8 s) (leg K 8)) 6 + (triples (form 8 s) (leg K 8)) 1 * (triples (form 8 s) (leg K 8)) 6 - (triples (form 8 s) (leg K 8)) 7 + (quints (form 8 s) (leg K 8)) 6 + (quints (form 8 s) (leg K 8)) 7 = 0 ∧
    0 + 1 - (triples (form 8 s) (leg K 8)) 2 - (triples (form 8 s) (leg K 8)) 1 - (triples (form 8 s) (leg K 8)) 0 + (quints (form 8 s) (leg K 8)) 0 - (triples (form 8 s) (leg K 8)) 7 + (triples (form 8 s) (leg K 8)) 2 * (triples (form 8 s) (leg K 8)) 7 + (quints (form 8 s) (leg K 8)) 7 = 0 ∧
    0 - (triples (form 8 s) (leg K 8)) 2 + (quints (form 8 s) (leg K 8)) 0 + (triples (form 8 s) (leg K 8)) 2 * (triples (form 8 s) (leg K 8)) 7 = 0 ∧
    0 - (triples (form 8 s) (leg K 8)) 6 + (triples (form 8 s) (leg K 8)) 1 * (triples (form 8 s) (leg K 8)) 6 + (quints (form 8 s) (leg K 8)) 6 = 0 := by
    simp only [l0, l6, l7, j0, j1, j2, j6, j7]
    exact cert
  obtain ⟨h0, h1, h2, h3⟩ := check
  have q0 : (charges (form 8 s) (src K 8) (leg K 8)) 0 = 0 := (tBlock_leg_eq_charge _ _).trans t0
  have q1 : (charges (form 8 s) (src K 8) (leg K 8)) 1 = 0 := (tBlock_leg_eq_charge _ _).trans t1
  have q2 : (charges (form 8 s) (src K 8) (leg K 8)) 2 = 0 := (tBlock_leg_eq_charge _ _).trans t2
  unfold F
  change ChiralAction.treeSum _ _ [leg K 8 0, leg K 8 1, leg K 8 2, leg K 8 3, leg K 8 4, leg K 8 5, leg K 8 6, leg K 8 7] = 0
  rw [source_cyclic _ _ (leg K 8), group3 _ _ _ q0 q1 q2]
  simp only [h0, h1, h2, h3, mul_zero, add_zero, zero_div]

end PionProjection.HiddenZeros.Eight
