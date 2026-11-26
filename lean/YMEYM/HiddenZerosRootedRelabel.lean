import YMEYM.HiddenZerosRootedSumBlocks

namespace PionProjection.HiddenZeros.Spine

def mapTriple {A B : Type*} (k : A → B) (p : RootedTriple A) : RootedTriple B :=
  (p.1.map k,p.2.1.map k,p.2.2.map k)

theorem mapTriple_injective {A B : Type*} (k : A → B) (inj : Function.Injective k) :
    Function.Injective (mapTriple k) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have e := List.map_injective_iff.mpr inj
  simp only [mapTriple,Prod.mk.injEq] at h ⊢
  exact ⟨e h.1,e h.2.1,e h.2.2⟩

theorem map_rootedTriples {A B : Type*} [DecidableEq A] [DecidableEq B] (k : A → B) (w : List A) :
    (rootedTriples w).image (mapTriple k) = rootedTriples (w.map k) := by
  ext q
  rcases q with ⟨a,b,c⟩
  constructor
  · intro h
    obtain ⟨⟨a',b',c'⟩,hp,hq⟩ := Finset.mem_image.mp h
    obtain ⟨hf,ha,hb,hc⟩ := mem_rootedTriples.mp hp
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hq |> (fun e => And.intro e.1 (Prod.mk.inj e.2))
    apply mem_rootedTriples.mpr
    simpa only [List.length_map,List.map_append] using
      And.intro (congrArg (List.map k) hf) (And.intro ha (And.intro hb hc))
  · intro h
    obtain ⟨hf,ha,hb,hc⟩ := mem_rootedTriples.mp h
    obtain ⟨ab,c',hw,hab,ec⟩ := List.append_eq_map_iff.mp hf
    obtain ⟨a',b',eab,ea,eb⟩ := List.map_eq_append_iff.mp hab
    refine Finset.mem_image.mpr ⟨(a',b',c'),mem_rootedTriples.mpr ⟨?_,?_,?_,?_⟩,?_⟩
    · simpa [eab] using hw.symm
    · change a'.length % 2 = 1; rw [← ea,List.length_map] at ha; exact ha
    · change b'.length % 2 = 1; rw [← eb,List.length_map] at hb; exact hb
    · change c'.length % 2 = 1; rw [← ec,List.length_map] at hc; exact hc
    · exact Prod.ext ea (Prod.ext eb ec)

theorem injective_leg {K : Type*} [Field K] (r : ℕ) : Function.Injective (leg K r) := by
  intro i j eq
  by_contra h
  have := congrFun eq i
  simpa [leg, Pi.single_eq_of_ne h] using this

theorem cyclic_word_head (r : ℕ) (i : Fin r) : cyc r i.val = i :: (cyc r i.val).tail := by
  have hi := i.isLt
  generalize h : cyc r i.val = w
  cases w with
  | nil =>
    have n := congrArg List.length h
    simp [cyc] at n; omega
  | cons a tail =>
    have hk : 0 < (cyc r i.val).length := by simp [cyc]; omega
    have he : ((cyc r i.val)[0]'hk).val = i.val := by simp [cyc, List.getElem_rotate,Nat.mod_eq_of_lt hi]
    simp only [h,List.getElem_cons_zero] at he
    simpa using Fin.ext he

end PionProjection.HiddenZeros.Spine
