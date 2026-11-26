import YMEYM.CayleyGramWords

/-! Nonempty actual endpoint domains at every finite multiplicity. -/
set_option autoImplicit false
namespace YMEYM.CayleyAllDomain
noncomputable section
open CayleyTrees CayleyGramFamily CayleyGramWords CayleyRemainderSpecialization
open scoped Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem remaining (i j : ι) (r : List ι) (hn : r.Nodup)
    (hlen : r.length = Fintype.card ι) (hL : 3 ≤ Fintype.card ι) :
    RemainingChannels (metric i j) leaf (Label.soft::(r.map Label.hard ++ [Label.half])) := by
  intro bs hbs b hb c hc h3 ho
  have hp := (List.mem_filter.mp hbs).1
  have hbl := length_add_two_le_of_mem_oddSplits hp hb
  simp only [List.length_cons,List.length_append,List.length_map,List.length_singleton,List.length_nil] at hbl
  apply channel_nonzero i j r hn hlen hL c
    (hc.trans (CayleyDegree.block_sublist hp hb)) h3 (by have := hc.length_le; omega)
  intro he
  have heq : c=b := hc.eq_of_length (by rw [he,List.length_map]; have := hc.length_le; rw [he,List.length_map] at this; omega)
  have hne := CayleyRemainingBlocks.remaining_block_ne Label.soft Label.half (r.map Label.hard)
    (by intro hz; have hh := congrArg List.length hz; simp only [List.length_map,List.length_nil] at hh; omega)
    (by simp) (by simp) bs hbs
  apply hne
  rw [← heq,he] at hb
  exact hb

theorem proper (i j : ι) (r : List ι) (hn : r.Nodup)
    (hlen : r.length = Fintype.card ι) (hL : 3 ≤ Fintype.card ι) :
    ProperChannels (metric i j) leaf (r.map Label.hard) := by
  intro c hc h3 ho hlt
  have hr : (r.map Label.hard).Sublist (Label.soft::(r.map Label.hard ++ [Label.half])) :=
    (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)
  apply channel_nonzero i j r hn hlen hL c (hc.trans hr) h3
    (by simpa using le_of_lt hlt)
  intro he
  rw [he] at hlt
  exact (Nat.lt_irrefl _ hlt)

theorem leaves_null (i j : ι) (hij : i≠j) (a : Label ι) : metric i j (leaf a) (leaf a) = 0 := by
  cases a with
  | soft => simp [leaf]
  | half => exact half_null i j
  | hard k => exact basis_null i j k hij

theorem hard_total :
    (((Finset.univ.toList : List ι).map Label.hard).map leaf).sum = mask Finset.univ := by
  have hn := (Finset.nodup_toList (Finset.univ : Finset ι)).map
    (f:=Label.hard) (by intro i j h; exact Label.hard.inj h)
  have h := sum_leaf _ hn
  have he : hardSet ((Finset.univ.toList : List ι).map Label.hard) = Finset.univ := by
    ext k
    simp
  simpa [he] using h

theorem all_sizes (L : ℕ) (hL : 3 ≤ L) :
    ∃ (B : LinearMap.BilinForm ℚ (Fin L → ℚ)) (p : Label (Fin L) → (Fin L → ℚ)),
      (∀ a, B (p a) (p a)=0) ∧ p Label.soft=0 ∧
      (∀ u v, B u v=B v u) ∧
      prop B (((Finset.univ.toList : List (Fin L)).map Label.hard).map p)=0 ∧
      (((Finset.univ.toList : List (Fin L)).map Label.hard).map p).sum + 2 • p Label.half=0 ∧
      RemainingChannels B p (Label.soft::((Finset.univ.toList : List (Fin L)).map Label.hard ++ [Label.half])) ∧
      ProperChannels B p ((Finset.univ.toList : List (Fin L)).map Label.hard) := by
  let i : Fin L := ⟨0,by omega⟩
  let j : Fin L := ⟨1,by omega⟩
  refine ⟨metric i j,leaf,leaves_null i j (by simp [i,j]),rfl,metric_symmetric i j,?_,?_,?_,?_⟩
  · rw [prop,total,hard_total,total_null]
  · rw [hard_total]
    ext k
    simp [leaf,half,mask]
  · exact remaining i j Finset.univ.toList (Finset.nodup_toList _) (by simp) (by simpa using hL)
  · exact proper i j Finset.univ.toList (Finset.nodup_toList _) (by simp) (by simpa using hL)

end
end YMEYM.CayleyAllDomain
