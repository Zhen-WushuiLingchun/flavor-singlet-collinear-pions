import YMEYM.PlanarTreeCore20261015

/-! Finite Cartesian enumeration of independent admissible planar trees.
Leaves retain their ordered occurrences even if their label values coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped Classical

namespace YMEYM.PlanarTreeEnumeration20261015
open YMEYM.ArcOddSplits20261015
open YMEYM.PlanarPartition20261015
open YMEYM.PlanarTreeCore20261015
variable {α : Type*}

def forestChoices : List (List (PlanarTree α)) → List (PlanarForest α)
  | [] => [.nil]
  | ts::rest => ts.flatMap fun t => (forestChoices rest).map (PlanarForest.cons t)

def enumerateTrees : ℕ → List α → List (PlanarTree α)
  | 0,_ => []
  | n+1,w => if w.length=1 then w.map PlanarTree.leaf else
      (oddSplits w).flatMap fun p =>
        (forestChoices (p.map (enumerateTrees n))).map PlanarTree.node

def completeTrees (w : List α) : List (PlanarTree α) := enumerateTrees w.length w

theorem forestChoices_all (buckets : List (List (PlanarTree α))) (P : PlanarTree α → Prop)
    (hP : ∀ bucket ∈ buckets, ∀ t ∈ bucket, P t) :
    ∀ f ∈ forestChoices buckets, ∀ t ∈ children f, P t := by
  induction buckets with
  | nil =>
    intro f hf t ht
    simp only [forestChoices,List.mem_singleton] at hf
    subst f
    simp [children] at ht
  | cons ts rest ih =>
    intro f hf t ht
    simp only [forestChoices,List.mem_flatMap] at hf
    obtain ⟨u,hu,hf⟩ := hf
    obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp hf
    simp only [children,List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact hP ts List.mem_cons_self _ hu
    · exact ih (fun b hb => hP b (List.mem_cons_of_mem _ hb)) tail htail t ht

theorem forestChoices_words (F : List α → List (PlanarTree α)) (p : List (List α))
    (hF : ∀ w ∈ p, ∀ t ∈ F w, leafWord t=w) :
    ∀ f ∈ forestChoices (p.map F), childWords f=p := by
  induction p with
  | nil =>
    intro f hf
    simp only [List.map_nil,forestChoices,List.mem_singleton] at hf
    subst f
    rfl
  | cons w p ih =>
    intro f hf
    simp only [List.map_cons,forestChoices,List.mem_flatMap] at hf
    obtain ⟨t,ht,hf⟩ := hf
    obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp hf
    simp only [childWords]
    rw [hF w List.mem_cons_self t ht,
      ih (fun b hb => hF b (List.mem_cons_of_mem _ hb)) tail htail]

theorem forestChoices_self (F : List α → List (PlanarTree α)) : ∀ (f : PlanarForest α),
    (∀ t ∈ children f, t ∈ F (leafWord t)) → f ∈ forestChoices ((childWords f).map F)
  | .nil,_ => by simp [childWords,forestChoices]
  | .cons t f,h => by
    simp only [childWords,List.map_cons,forestChoices,List.mem_flatMap]
    refine ⟨t,h t (by simp [children]),?_⟩
    apply List.mem_map.mpr
    exact ⟨f,forestChoices_self F f (fun u hu => h u (by simp [children,hu])),rfl⟩

theorem forestChoices_nodup (buckets : List (List (PlanarTree α)))
    (h : ∀ b ∈ buckets, b.Nodup) : (forestChoices buckets).Nodup := by
  induction buckets with
  | nil => simp [forestChoices]
  | cons ts rest ih =>
    have htail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [forestChoices]
    apply List.nodup_flatMap.mpr
    constructor
    · intro t _
      exact htail.map (fun x y hh => (PlanarForest.cons.inj hh).2)
    · apply (h ts List.mem_cons_self).imp
      intro t u htu f hft hfu
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hft
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hfu
      exact htu (PlanarForest.cons.inj he).1.symm

theorem enumerateTrees_sound (n : ℕ) : ∀ (w : List α) (t : PlanarTree α),
    t ∈ enumerateTrees n w → Admissible t ∧ leafWord t=w ∧ height t≤n := by
  induction n with
  | zero => intro w t ht; simp [enumerateTrees] at ht
  | succ n ih =>
    intro w t ht
    rw [enumerateTrees] at ht
    split_ifs at ht with hw
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at ht
      subst t
      simp [Admissible,leafWord,height]
    · obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
      obtain ⟨hflat,hne,ho,h3,hodd⟩ := mem_oddSplits_iff_forward hp
      have hwords : childWords f=p := forestChoices_words _ p
        (fun b _ u hu => (ih b u hu).2.1) f hf
      have hall : ∀ u ∈ children f, Admissible u ∧ height u≤n :=
        forestChoices_all _ _ (by
          intro bucket hb u hu
          obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
          exact ⟨(ih b u hu).1,(ih b u hu).2.2⟩) f hf
      have har : arity f=p.length := by rw [← childWords_length,hwords]
      refine ⟨⟨by omega,by omega,(admissibleForest_iff f).mpr (fun u hu => (hall u hu).1)⟩,?_,?_⟩
      · change forestWord f=w
        rw [← forestWord_flatten,hwords,hflat]
      · change forestHeight f+1≤n+1
        exact Nat.add_le_add_right ((forestHeight_le_iff f n).mpr (fun u hu => (hall u hu).2)) 1

theorem enumerateTrees_complete (n : ℕ) : ∀ (t : PlanarTree α) (w : List α),
    Admissible t → leafWord t=w → height t≤n → t ∈ enumerateTrees n w := by
  induction n with
  | zero =>
    intro t w ht hw hh
    cases t <;> simp [height] at hh
  | succ n ih =>
    intro t w ht hw hh
    cases t with
    | leaf a =>
      subst w
      simp [enumerateTrees,leafWord]
    | node f =>
      change forestWord f=w at hw
      have hp := root_partition f ht
      rw [hw] at hp
      obtain ⟨ho,h3,hv⟩ := ht
      have hlen := (forest_bounds f hv).1
      have hw1 : w.length≠1 := by rw [← hw]; omega
      have hhf : forestHeight f≤n := by simpa only [height,Nat.add_le_add_iff_right] using hh
      have hf : f ∈ forestChoices ((childWords f).map (enumerateTrees n)) :=
        forestChoices_self _ f (fun u hu => ih u (leafWord u)
          ((admissibleForest_iff f).mp hv u hu) rfl ((forestHeight_le_iff f n).mp hhf u hu))
      rw [enumerateTrees,ite_eq_right hw1,List.mem_flatMap]
      exact ⟨childWords f,hp,List.mem_map.mpr ⟨f,hf,rfl⟩⟩

theorem enumerateTrees_nodup (n : ℕ) : ∀ (w : List α), (enumerateTrees n w).Nodup := by
  induction n with
  | zero => intro w; simp [enumerateTrees]
  | succ n ih =>
    intro w
    rw [enumerateTrees]
    split_ifs with hw
    · exact (by
        obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw
        simp)
    · apply List.nodup_flatMap.mpr
      constructor
      · intro p _
        apply List.Nodup.map
        · intro f g he
          exact PlanarTree.node.inj he
        · apply forestChoices_nodup
          intro bucket hb
          obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
          exact ih b
      · apply (oddSplits_nodup w).imp_of_mem
        intro p q hp hq hpq t htp htq
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp htp
        obtain ⟨g,hg,he⟩ := List.mem_map.mp htq
        have hfg : g=f := PlanarTree.node.inj he
        subst g
        have hwp := forestChoices_words (enumerateTrees n) p
          (fun b _ u hu => (enumerateTrees_sound n b u hu).2.1) f hf
        have hwq := forestChoices_words (enumerateTrees n) q
          (fun b _ u hu => (enumerateTrees_sound n b u hu).2.1) f hg
        exact hpq (hwp.symm.trans hwq)

theorem completeTrees_mem (t : PlanarTree α) (w : List α) :
    t ∈ completeTrees w ↔ Admissible t ∧ leafWord t=w := by
  constructor
  · intro ht
    exact ⟨(enumerateTrees_sound w.length w t ht).1,(enumerateTrees_sound w.length w t ht).2.1⟩
  · rintro ⟨ht,hw⟩
    apply enumerateTrees_complete w.length t w ht hw
    rw [← hw]
    exact (tree_bounds t ht).2

theorem completeTrees_nodup (w : List α) : (completeTrees w).Nodup := enumerateTrees_nodup _ _

end YMEYM.PlanarTreeEnumeration20261015
