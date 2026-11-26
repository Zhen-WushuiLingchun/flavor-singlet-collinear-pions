/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-partition-collapse-283-20261002/ActualF4Collapse283.lean`.
Original SHA-256 `8c7ddf37db993b8122092edd7ec808c1e6ec1863777db14c281b7d48d0be4efa`. -/
import YMEYM.ActualF4Partitions283

/-! Collapse and expansion of one nonempty positional interval. -/
set_option autoImplicit false

namespace YMEYM.ActualF4PartitionCollapse283
open YMEYM.TensorGenerators275

def collapseLabel (I : List ℕ) (node x : ℕ) : Option ℕ :=
  if x = I.headD 0 then some node else if x ∈ I then none else some x

def collapse (I : List ℕ) (node : ℕ) (u : List ℕ) : List ℕ :=
  u.filterMap (collapseLabel I node)

def expand (I : List ℕ) (node : ℕ) (u : List ℕ) : List ℕ :=
  u.flatMap (fun x => if x = node then I else [x])

def carrier (I : List ℕ) (bs : List (List ℕ)) : Prop :=
  ∃ slot : Fin 4, I <:+: blockAt bs slot

theorem carrier_iff {I : List ℕ} {bs : List (List ℕ)} (hl : bs.length = 4) :
    carrier I bs ↔ ∃ b ∈ bs, I <:+: b := by
  constructor
  · rintro ⟨slot, hi⟩
    have hs : slot.val < bs.length := by omega
    refine ⟨blockAt bs slot, ?_, hi⟩
    change bs.getD slot.val [] ∈ bs
    rw [List.getD_eq_getElem bs [] hs]
    exact List.getElem_mem hs
  · rintro ⟨b, hb, hi⟩
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 hb
    refine ⟨⟨n, by omega⟩, ?_⟩
    change I <:+: bs.getD n []
    rw [List.getD_eq_getElem bs [] hn, he]
    exact hi

theorem rotated_filterMap {α β : Type*} {u v : List α} (h : u ~r v)
    (f : α → Option β) : u.filterMap f ~r v.filterMap f := by
  obtain ⟨r, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filterMap_append]
  have hs : (u.take (r % u.length)).filterMap f ++
      (u.drop (r % u.length)).filterMap f = u.filterMap f := by
    rw [← List.filterMap_append, List.take_append_drop]
  rw [← hs]
  exact List.isRotated_append

theorem rotated_flatMap {α β : Type*} {u v : List α} (h : u ~r v)
    (f : α → List β) : u.flatMap f ~r v.flatMap f := by
  obtain ⟨r, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
  have hs : (u.take (r % u.length)).flatMap f ++
      (u.drop (r % u.length)).flatMap f = u.flatMap f := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [← hs]
  exact List.isRotated_append

theorem collapse_append (I : List ℕ) (node : ℕ) (u v : List ℕ) :
    collapse I node (u ++ v) = collapse I node u ++ collapse I node v := by
  simp [collapse]

theorem expand_append (I : List ℕ) (node : ℕ) (u v : List ℕ) :
    expand I node (u ++ v) = expand I node u ++ expand I node v := by
  simp [expand]

theorem collapse_disjoint {I u : List ℕ} (node : ℕ) (hI : I ≠ [])
    (hd : List.Disjoint u I) : collapse I node u = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hx : x ∉ I := fun hx => List.disjoint_left.1 hd List.mem_cons_self hx
    have hh : x ≠ I.headD 0 := by
      intro he
      apply hx
      rcases I with _ | ⟨a, t⟩
      · exact (hI rfl).elim
      · exact List.mem_cons.2 (Or.inl (by simpa using he))
    have hu : List.Disjoint u I :=
      List.disjoint_left.2 (fun _ hu hi => List.disjoint_left.1 hd (List.mem_cons_of_mem x hu) hi)
    change (x :: u).filterMap (collapseLabel I node) = x :: u
    rw [List.filterMap_cons, show collapseLabel I node x = some x by
      simp only [collapseLabel, ite_eq_right hh, ite_eq_right hx]]
    change x :: collapse I node u = x :: u
    rw [ih hu]

theorem collapse_self {I : List ℕ} (node : ℕ) (hI : I ≠ []) (hn : I.Nodup) :
    collapse I node I = [node] := by
  rcases I with _ | ⟨a, t⟩
  · exact (hI rfl).elim
  · have ha : a ∉ t := (List.nodup_cons.1 hn).1
    have ht : t.filterMap (collapseLabel (a :: t) node) = [] := by
      apply List.filterMap_eq_nil_iff.2
      intro x hx
      have hxne : x ≠ a := by intro he; exact ha (he ▸ hx)
      simp [collapseLabel, hxne, List.mem_cons_of_mem a hx]
    simp [collapse, collapseLabel, ht]

theorem expand_of_not_mem {I u : List ℕ} {node : ℕ} (hn : node ∉ u) :
    expand I node u = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hx : x ≠ node := by intro he; exact hn (he ▸ List.mem_cons_self)
    have ht : node ∉ u := fun h => hn (List.mem_cons_of_mem x h)
    simpa [expand, hx] using congrArg (List.cons x) (ih ht)

theorem expand_nonempty {I u : List ℕ} (node : ℕ) (hI : I ≠ []) (hu : u ≠ []) :
    expand I node u ≠ [] := by
  rcases u with _ | ⟨x, u⟩
  · exact (hu rfl).elim
  · by_cases hx : x = node <;> simp [expand, hx, hI]

theorem flatten_map_collapse (I : List ℕ) (node : ℕ) (bs : List (List ℕ)) :
    (bs.map (collapse I node)).flatten = collapse I node bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [collapse_append, ih]

theorem flatten_map_expand (I : List ℕ) (node : ℕ) (bs : List (List ℕ)) :
    (bs.map (expand I node)).flatten = expand I node bs.flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [expand_append, ih]

theorem expand_collapse_infix {I u : List ℕ} {node : ℕ} (hI : I ≠ [])
    (hu : u.Nodup) (hnode : node ∉ u) (hi : I <:+: u) :
    expand I node (collapse I node u) = u := by
  obtain ⟨a, b, rfl⟩ := hi
  have hnI : I.Nodup := (List.nodup_append.1 (List.nodup_append.1 hu).1).2.1
  have hdA : List.Disjoint a I := (List.nodup_append'.1 (List.nodup_append'.1 hu).1).2.2
  have hdB : List.Disjoint b I :=
    List.disjoint_left.2 (fun _ hx hi =>
      List.disjoint_left.1 (List.nodup_append'.1 hu).2.2 (List.mem_append_right a hi) hx)
  have hnA : node ∉ a := fun h => hnode (List.mem_append_left b (List.mem_append_left I h))
  have hnB : node ∉ b := fun h => hnode (List.mem_append_right _ h)
  rw [collapse_append, collapse_append, collapse_disjoint node hI hdA,
    collapse_disjoint node hI hdB, collapse_self node hI hnI,
    expand_append, expand_append, expand_of_not_mem hnA, expand_of_not_mem hnB]
  simp [expand]

theorem expand_collapse_partition {I : List ℕ} {node : ℕ} {bs : List (List ℕ)}
    (hI : I ≠ []) (hflat : bs.flatten.Nodup) (hnode : node ∉ bs.flatten)
    (hcarrier : ∃ b ∈ bs, I <:+: b) :
    (bs.map (collapse I node)).map (expand I node) = bs := by
  obtain ⟨b, hb, hi⟩ := hcarrier
  obtain ⟨hall, hdis⟩ := List.nodup_flatten.1 hflat
  rw [List.map_map]
  suffices he : bs.map (expand I node ∘ collapse I node) = bs.map id by simpa using he
  apply List.map_congr_left -- every other block is disjoint from I
  intro u hu
  change expand I node (collapse I node u) = u
  have hnu : node ∉ u := fun hn => hnode (List.mem_flatten.2 ⟨u, hu, hn⟩)
  by_cases he : u = b
  · subst u
    exact expand_collapse_infix hI (hall b hb) hnu hi
  · have hdu : List.Disjoint u I := List.disjoint_left.2 (fun _ hx hix =>
      List.disjoint_left.1 (hdis.forall hu hb he) hx (hi.subset hix))
    rw [collapse_disjoint node hI hdu, expand_of_not_mem hnu]

theorem collapse_expand_lower {I J : List ℕ} {node : ℕ} (hI : I ≠ [])
    (hn : (I ++ J).Nodup)
    {u : List ℕ} (hu : ∀ x ∈ u, x ∈ node :: J) :
    collapse I node (expand I node u) = u := by
  have hnI := (List.nodup_append.1 hn).1
  have hd := (List.nodup_append'.1 hn).2.2
  unfold collapse expand
  rw [List.filterMap_flatMap]
  have hkey : ∀ x ∈ u,
      (if x = node then I else [x]).filterMap (collapseLabel I node) = [x] := by
    intro x hx
    by_cases hxnode : x = node
    · subst x
      simpa [collapse] using collapse_self node hI hnI
    · have hxJ : x ∈ J := (List.mem_cons.1 (hu x hx)).resolve_left hxnode
      have hxI : x ∉ I := fun hi => List.disjoint_left.1 hd hi hxJ
      have hs : List.Disjoint [x] I := by simpa using hxI
      simpa [hxnode, collapse] using collapse_disjoint node hI hs
  have he : u.flatMap (fun x => (if x = node then I else [x]).filterMap
      (collapseLabel I node)) = u.flatMap (fun x => [x]) := by
    induction u with
    | nil => rfl
    | cons x u ih =>
      rw [List.flatMap_cons, List.flatMap_cons, hkey x List.mem_cons_self]
      congr 1
      exact ih (fun y hy => hu y (List.mem_cons_of_mem x hy))
        (fun y hy => hkey y (List.mem_cons_of_mem x hy))
  simpa using he

end YMEYM.ActualF4PartitionCollapse283
