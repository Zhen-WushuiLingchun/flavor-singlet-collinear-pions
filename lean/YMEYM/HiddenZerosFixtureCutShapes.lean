import YMEYM.HiddenZerosFixtureCertificates

namespace PionProjection.HiddenZeros
open YMEYM ChiralAction

/-- A cut of a fixed cyclic word is uniquely determined by its ordered block lengths. -/
def fixtureShapeCut {α : Type*} (w : List α) : List ℕ → List (List α)
  | [] => []
  | n :: ns => w.take n :: fixtureShapeCut (w.drop n) ns

theorem fixtureShapeCut_flatten {α : Type*} (p : List (List α)) :
    fixtureShapeCut p.flatten (p.map List.length) = p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [fixtureShapeCut, ih]

def fixtureSourceShapes (r : ℕ) : List (List ℕ) :=
  (srcSplits (List.replicate r ())).map (List.map List.length)

theorem fixtureSourceShapes_eq {α : Type*} (w : List α) :
    fixtureSourceShapes w.length = (srcSplits w).map (List.map List.length) := by
  have eq : w.map (fun _ => ()) = List.replicate w.length () := by simp
  rw [fixtureSourceShapes,← eq,srcSplits_map,List.map_map]
  apply List.map_congr_left
  intro p _
  simp [Function.comp_def,List.map_map]

theorem fixtureCutShapes_rotation (r j : ℕ) :
    ((srcSplits (cyc r j)).filter fun p => decide (j < (p.getLastD []).length)) =
      ((fixtureSourceShapes r).filter fun ns => decide (j < ns.getLastD 0)).map
        (fixtureShapeCut (cyc r j)) := by
  let w := cyc r j
  have len : w.length = r := by simp [w,cyc]
  have shapes := fixtureSourceShapes_eq w
  rw [len] at shapes
  rw [shapes,List.filter_map,List.map_map]
  change (srcSplits w).filter _ = _
  have lf (p : List (List (Fin r))) :
      (p.map List.length).getLastD 0 = (p.getLastD []).length := by
    induction p with
    | nil => rfl
    | cons b p ih => cases p <;> first | rfl | exact ih
  have hfilter : ((srcSplits w).filter fun p =>
      decide (j < (p.map List.length).getLastD 0)) =
      ((srcSplits w).filter fun p => decide (j < (p.getLastD []).length)) := by
    simp_rw [lf]
  change _ = (List.map _ ((srcSplits w).filter fun p => decide (j < (p.map List.length).getLastD 0)))
  rw [hfilter]
  conv_lhs => rw [← List.map_id (l := (srcSplits w).filter _)]
  apply List.map_congr_left
  intro p hp
  have flat := (mem_srcSplits_iff.mp (List.mem_filter.mp hp).1).1
  change p = fixtureShapeCut w (p.map List.length)
  rw [← flat, fixtureShapeCut_flatten]

noncomputable def fixtureRotationWithShapes (r j : ℕ) (shapes : List (List ℕ)) (qs : List ℚ)
    (currents : List (List ℚ)) : ℚ :=
  ((shapes.filter fun ns => decide (j < ns.getLastD 0)).map fun ns =>
    let p := fixtureShapeCut (cyc r j) ns
    let v := fixtureVertex (p.map fun b => (b.map fun i => qs.getD i.val 0).sum)
    if v = 0 then 0 else v * (p.map (fixtureLookup currents)).prod).sum

theorem fixtureRotationWithShapes_eq (r j : ℕ) (shapes : List (List ℕ))
    (h : fixtureSourceShapes r = shapes) (qs : List ℚ) (currents : List (List ℚ)) :
    fixtureCandidateRotation r j qs currents = fixtureRotationWithShapes r j shapes qs currents := by
  simp only [fixtureCandidateRotation, fixtureCutShapes_rotation, h, List.map_map]
  rfl

end PionProjection.HiddenZeros
