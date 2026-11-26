import YMEYM.BGInteriorChannels20261008

/-! Literal cut insertion in actual finite deconcatenations. No cut equality
of currents is a hypothesis of these combinatorial dictionaries. -/
namespace YMEYM.BGInteriorExpansion20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140

/-- Expand the fresh contracted letter to the original marked word. -/
def inflateCut (I : List ℕ) (q : ℕ) (A : List ℕ) : List ℕ :=
  A.flatMap (fun a => if a = q then I else [a])

theorem inflateCut_append (I : List ℕ) (q : ℕ) (A B : List ℕ) :
    inflateCut I q (A ++ B) = inflateCut I q A ++ inflateCut I q B := by
  simp only [inflateCut,List.flatMap_append]

theorem inflateCut_node (I : List ℕ) (q : ℕ) : inflateCut I q [q] = I := by
  simp [inflateCut]

theorem inflateCut_external (I : List ℕ) (q : ℕ) (A : List ℕ) (h : q ∉ A) :
    inflateCut I q A = A := by
  induction A with
  | nil => simp [inflateCut]
  | cons a A ih =>
    have ha : a ≠ q := by intro he; exact h (by simp [he])
    have ht : q ∉ A := by intro he; exact h (by simp [he])
    simpa only [inflateCut,List.flatMap_cons,ite_eq_right ha,List.singleton_append] using
      congrArg (a :: ·) (ih ht)

theorem inflateCut_context (X I Z : List ℕ) (q : ℕ)
    (hX : q ∉ X) (hZ : q ∉ Z) :
    inflateCut I q (X ++ [q] ++ Z) = X ++ I ++ Z := by
  rw [inflateCut_append,inflateCut_append,inflateCut_external I q X hX,
    inflateCut_external I q Z hZ,inflateCut_node]

/-- Exact ordered list of cuts before, inside, and after a nonempty middle
block. This is the original decomp2, not a replacement partition definition. -/
theorem decomp2_three_blocks (X I Z : List ℕ)
    (hX : X ≠ []) (hI : I ≠ []) (hZ : Z ≠ []) :
    decomp2 (X ++ I ++ Z) =
      (decomp2 X).map (fun p => (p.1,p.2 ++ I ++ Z)) ++
      [(X,I ++ Z)] ++
      (decomp2 I).map (fun p => (X ++ p.1,p.2 ++ Z)) ++
      [(X ++ I,Z)] ++
      (decomp2 Z).map (fun p => (X ++ I ++ p.1,p.2)) := by
  rw [decomp2_append_marked (X ++ I) Z (by simp [hX]) hZ,
    decomp2_append_marked X I hX hI]
  simp only [List.map_append,List.map_cons,List.map_map,
    Function.comp_def,List.append_assoc,List.cons_append,List.nil_append]

/-- Re-expansion of the actual contracted two-block deconcatenations lists
exactly every cut outside the marked interval, in the original order. -/
theorem decomp2_inflated_context (X I Z : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hZ : Z ≠ []) (hqX : q ∉ X) (hqZ : q ∉ Z) :
    (decomp2 (X ++ [q] ++ Z)).map (fun p =>
      (inflateCut I q p.1,inflateCut I q p.2)) =
      (decomp2 X).map (fun p => (p.1,p.2 ++ I ++ Z)) ++
      [(X,I ++ Z)] ++ [(X ++ I,Z)] ++
      (decomp2 Z).map (fun p => (X ++ I ++ p.1,p.2)) := by
  let F := fun p : List ℕ × List ℕ =>
    (inflateCut I q p.1,inflateCut I q p.2)
  have hx : (decomp2 X).map (fun p => F (p.1,p.2 ++ [q] ++ Z)) =
      (decomp2 X).map (fun p => (p.1,p.2 ++ I ++ Z)) := by
    apply List.map_congr_left
    intro a ha
    have hs := sublist_block_two ha
    have h₁ : q ∉ a.1 := fun h => hqX (hs.1.mem h)
    have h₂ : q ∉ a.2 := fun h => hqX (hs.2.mem h)
    simp only [F,inflateCut_append,inflateCut_external I q a.1 h₁,
      inflateCut_external I q a.2 h₂,inflateCut_external I q Z hqZ,inflateCut_node]
  have hz : (decomp2 Z).map (fun p => F (X ++ [q] ++ p.1,p.2)) =
      (decomp2 Z).map (fun p => (X ++ I ++ p.1,p.2)) := by
    apply List.map_congr_left
    intro a ha
    have hs := sublist_block_two ha
    have h₁ : q ∉ a.1 := fun h => hqZ (hs.1.mem h)
    have h₂ : q ∉ a.2 := fun h => hqZ (hs.2.mem h)
    simp only [F,inflateCut_append,inflateCut_external I q a.1 h₁,
      inflateCut_external I q a.2 h₂,inflateCut_external I q X hqX,inflateCut_node]
  rw [decomp2_three_blocks X [q] Z hX (by simp) hZ]
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,decomp2,List.append_nil]
  change (decomp2 X).map (fun p => F (p.1,p.2 ++ [q] ++ Z)) ++
      [F (X,[q] ++ Z)] ++ [F (X ++ [q],Z)] ++
      (decomp2 Z).map (fun p => F (X ++ [q] ++ p.1,p.2)) = _
  rw [hx,hz]
  simp only [F,inflateCut_append,inflateCut_external I q X hqX,
    inflateCut_external I q Z hqZ,inflateCut_node]

/-- A genuine finite insertion identity: outside-cut partitions are exactly
the contracted partitions; the sole remainder consists of cuts inside I. -/
theorem sum_decomp2_interior_insertion {M : Type*} [AddCommMonoid M]
    (X I Z : List ℕ) (q : ℕ) (hX : X ≠ []) (hI : I ≠ []) (hZ : Z ≠ [])
    (hqX : q ∉ X) (hqZ : q ∉ Z) (f : List ℕ × List ℕ → M) :
    ((decomp2 (X ++ I ++ Z)).map f).sum =
      ((decomp2 (X ++ [q] ++ Z)).map (fun p =>
        f (inflateCut I q p.1,inflateCut I q p.2))).sum +
      ((decomp2 I).map (fun p => f (X ++ p.1,p.2 ++ Z))).sum := by
  have hc := decomp2_inflated_context X I Z q hX hZ hqX hqZ
  have he : ((decomp2 (X ++ [q] ++ Z)).map (fun p =>
      f (inflateCut I q p.1,inflateCut I q p.2))).sum =
      (((decomp2 X).map (fun p => (p.1,p.2 ++ I ++ Z)) ++
      [(X,I ++ Z)] ++ [(X ++ I,Z)] ++
      (decomp2 Z).map (fun p => (X ++ I ++ p.1,p.2))).map f).sum := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun l => (l.map f).sum) hc
  rw [he,decomp2_three_blocks X I Z hX hI hZ]
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,List.sum_append,List.sum_cons,List.sum_nil]
  abel


theorem decomp2_inflated_suffix (X I : List ℕ) (q : ℕ)
    (hX : X ≠ []) (hqX : q ∉ X) :
    (decomp2 (X ++ [q])).map (fun p =>
      (inflateCut I q p.1,inflateCut I q p.2)) =
      (decomp2 X).map (fun p => (p.1,p.2 ++ I)) ++ [(X,I)] := by
  let F := fun p : List ℕ × List ℕ => (inflateCut I q p.1,inflateCut I q p.2)
  have hx : (decomp2 X).map (fun p => F (p.1,p.2 ++ [q])) =
      (decomp2 X).map (fun p => (p.1,p.2 ++ I)) := by
    apply List.map_congr_left
    intro a ha
    have hs := sublist_block_two ha
    have h₁ : q ∉ a.1 := fun h => hqX (hs.1.mem h)
    have h₂ : q ∉ a.2 := fun h => hqX (hs.2.mem h)
    simp only [F,inflateCut_append,inflateCut_external I q a.1 h₁,
      inflateCut_external I q a.2 h₂,inflateCut_node]
  rw [decomp2_append_marked X [q] hX (by simp)]
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,decomp2]
  change (decomp2 X).map (fun p => F (p.1,p.2 ++ [q])) ++ [F (X,[q])] = _
  rw [hx]
  simp only [F,inflateCut_external I q X hqX,inflateCut_node]

theorem decomp2_inflated_prefix (I Z : List ℕ) (q : ℕ)
    (hZ : Z ≠ []) (hqZ : q ∉ Z) :
    (decomp2 ([q] ++ Z)).map (fun p =>
      (inflateCut I q p.1,inflateCut I q p.2)) =
      [(I,Z)] ++ (decomp2 Z).map (fun p => (I ++ p.1,p.2)) := by
  let F := fun p : List ℕ × List ℕ => (inflateCut I q p.1,inflateCut I q p.2)
  have hz : (decomp2 Z).map (fun p => F ([q] ++ p.1,p.2)) =
      (decomp2 Z).map (fun p => (I ++ p.1,p.2)) := by
    apply List.map_congr_left
    intro a ha
    have hs := sublist_block_two ha
    have h₁ : q ∉ a.1 := fun h => hqZ (hs.1.mem h)
    have h₂ : q ∉ a.2 := fun h => hqZ (hs.2.mem h)
    simp only [F,inflateCut_append,inflateCut_external I q a.1 h₁,
      inflateCut_external I q a.2 h₂,inflateCut_node]
  rw [decomp2_append_marked [q] Z (by simp) hZ]
  simp only [List.map_cons,List.map_nil,List.map_map,
    Function.comp_def,decomp2,List.nil_append]
  change [F ([q],Z)] ++ (decomp2 Z).map (fun p => F ([q] ++ p.1,p.2)) = _
  rw [hz]
  simp only [F,inflateCut_external I q Z hqZ,inflateCut_node]

/-- The actual binary insertion dictionary covers interior, either endpoint,
and zero exterior; no artificial nonempty child context is required. -/
theorem sum_decomp2_insertion {M : Type*} [AddCommMonoid M]
    (X I Z : List ℕ) (q : ℕ) (hI : I ≠ [])
    (hqX : q ∉ X) (hqZ : q ∉ Z) (f : List ℕ × List ℕ → M) :
    ((decomp2 (X ++ I ++ Z)).map f).sum =
      ((decomp2 (X ++ [q] ++ Z)).map (fun p =>
        f (inflateCut I q p.1,inflateCut I q p.2))).sum +
      ((decomp2 I).map (fun p => f (X ++ p.1,p.2 ++ Z))).sum := by
  by_cases hX : X = []
  · subst X
    by_cases hZ : Z = []
    · subst Z
      simp only [List.nil_append,List.append_nil,decomp2,List.map_nil,List.sum_nil,zero_add]
    · have hc := congrArg (fun l => (l.map f).sum) (decomp2_inflated_prefix I Z q hZ hqZ)
      simp only [List.map_map,Function.comp_def,List.map_append,List.map_cons,
        List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero] at hc
      simp only [List.nil_append] at hc ⊢
      rw [hc,decomp2_append_marked I Z hI hZ]
      simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def,
        List.sum_append,List.sum_cons]
      abel
  · by_cases hZ : Z = []
    · subst Z
      have hc := congrArg (fun l => (l.map f).sum) (decomp2_inflated_suffix X I q hX hqX)
      simp only [List.map_map,Function.comp_def,List.map_append,List.map_cons,
        List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero] at hc
      simp only [List.append_nil] at hc ⊢
      rw [hc,decomp2_append_marked X I hX hI]
      simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def,
        List.sum_append,List.sum_cons]
      abel
    · exact sum_decomp2_interior_insertion X I Z q hX hI hZ hqX hqZ f

end YMEYM.BGInteriorExpansion20261008
