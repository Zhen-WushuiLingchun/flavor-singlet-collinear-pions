import YMEYM.QTDSActionParity20261002

set_option autoImplicit false
namespace YMEYM.QTDSTreeIncidence20261003
open QTDSActionParity20261002
noncomputable section
variable {V : Type*} [Fintype V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Each internal neighbour is one incoming half-edge; external leaves are
separate positional slots, even when their physical labels coincide. -/
abbrev Slots (ext : V → ℕ) (v : V) := G.neighborSet v ⊕ Fin (ext v)

def slotDiagonal (ext : V → ℕ) (v : V) : Slots G ext v → Bool
  | Sum.inl u => decide (H.Adj v u.val)
  | Sum.inr _ => false

/-- No local degree equation is assumed: the true diagonal slots are exactly
the neighbours in the selected internal-edge subgraph. -/
def diagonalSlotsEquiv (hHG : H ≤ G) (ext : V → ℕ) (v : V) :
    {s : Slots G ext v // slotDiagonal G H ext v s = true} ≃ H.neighborSet v where
  toFun s := match s with
    | ⟨Sum.inl u, hu⟩ => ⟨u.val, by simpa [slotDiagonal] using hu⟩
    | ⟨Sum.inr _, hu⟩ => False.elim (by simp [slotDiagonal] at hu)
  invFun u := ⟨Sum.inl ⟨u.val, hHG u.property⟩, by simpa only [slotDiagonal, decide_eq_true_eq, SimpleGraph.mem_neighborSet] using u.property⟩
  left_inv s := by
    rcases s with ⟨s, hs⟩
    cases s with
    | inl u => rfl
    | inr u => simp [slotDiagonal] at hs
  right_inv u := rfl

def slotIndex (ext : V → ℕ) (v : V) :
    Fin (Fintype.card (Slots G ext v)) ≃ Slots G ext v :=
  (Fintype.equivFin (Slots G ext v)).symm

def indexedDiagonal (ext : V → ℕ) (v : V)
    (j : Fin (Fintype.card (Slots G ext v))) : Bool :=
  slotDiagonal G H ext v (slotIndex G ext v j)

theorem diagonal_count (hHG : H ≤ G) (ext : V → ℕ) (v : V) :
    (Finset.univ.filter fun j => indexedDiagonal G H ext v j).card = H.degree v := by
  classical
  have he : {j : Fin (Fintype.card (Slots G ext v)) // indexedDiagonal G H ext v j = true} ≃
      {s : Slots G ext v // slotDiagonal G H ext v s = true} :=
    Equiv.subtypeEquiv (slotIndex G ext v) (fun _ => Iff.rfl)
  have hc := Fintype.card_congr (he.trans (diagonalSlotsEquiv G H hHG ext v))
  rw [← H.card_neighborSet_eq_degree v]
  calc
    _ = Fintype.card {j : Fin (Fintype.card (Slots G ext v)) //
        indexedDiagonal G H ext v j = true} := by
      simp only [Fintype.card_subtype]
    _ = _ := hc

section LiteralVertices
attribute [local instance] Classical.propDecidable
variable {K I q : Type*} [Field K] [CharZero K]
  [Fintype I] [DecidableEq I] [Fintype q]

/-- Apply the actual action coefficient theorem with the incidence count now
proved from neighbour slots, rather than supplied as a physical interface. -/
theorem active_tree_no_diagonal (hG : G.IsAcyclic) (hHG : H ≤ G)
    (ext mv : V → ℕ) (S : Matrix I I K) (hS : S * S = 1)
    (L : ∀ v, Fin (Fintype.card (Slots G ext v)) → Matrix I I K)
    (hL : ∀ v j, S * L v j * S = if indexedDiagonal G H ext v j then L v j else -L v j)
    (g : Matrix q q K) (im : K)
    (p : ∀ v, Fin (Fintype.card (Slots G ext v)) → q → K)
    (t : ∀ v, Fin (Fintype.card (Slots G ext v)) → K)
    (hactive : ∀ v,
      MvPowerSeries.coeff (ChiralAction.sqf (Fintype.card (Slots G ext v)))
        (kineticJet g im (p v) (L v) (mv v)) ≠ 0 ∨
      MvPowerSeries.coeff (ChiralAction.sqf (Fintype.card (Slots G ext v)))
        (sourceJet (L v) (t v) (mv v)) ≠ 0) : H = ⊥ := by
  exact literal_vertex_forest_no_diagonal G H hG hHG S hS
    (fun v => Fintype.card (Slots G ext v)) mv L (indexedDiagonal G H ext)
    hL (diagonal_count G H hHG ext) g im p t hactive

/-- Literal vertex factors before propagator factors or color-basis summation. -/
def vertexFactor (ext mv : V → ℕ)
    (L : ∀ v, Fin (Fintype.card (Slots G ext v)) → Matrix I I K)
    (g : Matrix q q K) (im : K)
    (p : ∀ v, Fin (Fintype.card (Slots G ext v)) → q → K)
    (t : ∀ v, Fin (Fintype.card (Slots G ext v)) → K) (source : V → Bool) (v : V) : K :=
  if source v then
    MvPowerSeries.coeff (ChiralAction.sqf (Fintype.card (Slots G ext v)))
      (sourceJet (L v) (t v) (mv v))
  else
    MvPowerSeries.coeff (ChiralAction.sqf (Fintype.card (Slots G ext v)))
      (kineticJet g im (p v) (L v) (mv v))

/-- A term with a diagonal internal edge vanishes, without any nonzero-vertex
assumption. Kinetic and source insertions use their literal action coefficients. -/
theorem diagonal_tree_vertex_product_zero (hG : G.IsAcyclic) (hHG : H ≤ G)
    (ext mv : V → ℕ) (S : Matrix I I K) (hS : S * S = 1)
    (L : ∀ v, Fin (Fintype.card (Slots G ext v)) → Matrix I I K)
    (hL : ∀ v j, S * L v j * S = if indexedDiagonal G H ext v j then L v j else -L v j)
    (g : Matrix q q K) (im : K)
    (p : ∀ v, Fin (Fintype.card (Slots G ext v)) → q → K)
    (t : ∀ v, Fin (Fintype.card (Slots G ext v)) → K) (source : V → Bool)
    (hH : H ≠ ⊥) : ∏ v, vertexFactor G ext mv L g im p t source v = 0 := by
  classical
  by_contra hn
  apply hH
  apply active_tree_no_diagonal G H hG hHG ext mv S hS L hL g im p t
  intro v
  have hv := (Finset.prod_ne_zero_iff.mp hn) v (Finset.mem_univ v)
  cases hs : source v with
  | false => exact Or.inl (by simpa only [vertexFactor, hs, Bool.false_eq_true, ite_false] using hv)
  | true => exact Or.inr (by simpa only [vertexFactor, hs, ite_true] using hv)

/-- Finite internal-state sums may be restricted to the off-diagonal sector.
The scalar edge factors are arbitrary: no inverse at a singular channel is used. -/
theorem state_sum_restricts_to_off_diagonal {C : Type*} (states : Finset C)
    (hG : G.IsAcyclic) (Hs : C → SimpleGraph V)
    (hsub : ∀ c, Hs c ≤ G) (ext mv : V → ℕ)
    (S : Matrix I I K) (hS : S * S = 1)
    (Ls : ∀ _c : C, ∀ v, Fin (Fintype.card (Slots G ext v)) → Matrix I I K)
    (g : Matrix q q K) (im : K)
    (p : ∀ v, Fin (Fintype.card (Slots G ext v)) → q → K)
    (t : ∀ v, Fin (Fintype.card (Slots G ext v)) → K)
    (source : V → Bool) (edgeFactors : C → K)
    [∀ c, DecidableRel (Hs c).Adj]
    (hLs : ∀ c v j, S * Ls c v j * S =
      if indexedDiagonal G (Hs c) ext v j then Ls c v j else -Ls c v j) :
    ∑ c ∈ states, edgeFactors c * ∏ v, vertexFactor G ext mv (Ls c) g im p t source v =
      ∑ c ∈ states.filter (fun c => Hs c = ⊥),
        edgeFactors c * ∏ v, vertexFactor G ext mv (Ls c) g im p t source v := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hH : Hs c = ⊥
  · simp only [hH, ite_true]
  · rw [diagonal_tree_vertex_product_zero G (Hs c) hG (hsub c) ext mv S hS
      (Ls c) (hLs c) g im p t source hH]
    simp [hH]

end LiteralVertices

end
end YMEYM.QTDSTreeIncidence20261003
