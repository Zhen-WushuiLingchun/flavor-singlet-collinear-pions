/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-partition-collapse-283-20261002/ActualF4PartitionCollapse283.lean`.
Original SHA-256 `66ca80fc068bca6ac879c103040fd1854beea48e11d5276c394b841ffbef9970`. -/
import YMEYM.ActualF4Collapse283

/-! Multiplicity-preserving collapse of the literal cyclic four-block list. -/
set_option autoImplicit false

namespace YMEYM.ActualF4PartitionCollapse283
open YMEYM.TensorGenerators275

def carrierBlockings (I J : List ℕ) : List (List (List ℕ)) :=
  (fourBlockings (I ++ J)).filter (fun bs => decide (∃ slot : Fin 4, I <:+: blockAt bs slot))

theorem mem_carrierBlockings {I J : List ℕ} {bs : List (List ℕ)} :
    bs ∈ carrierBlockings I J ↔ bs ∈ fourBlockings (I ++ J) ∧ carrier I bs := by
  simp [carrierBlockings, carrier]

theorem collapse_order {I J : List ℕ} (node : ℕ) (hI : I ≠ [])
    (hn : (I ++ J).Nodup) : collapse I node (I ++ J) = node :: J := by
  rw [collapse_append, collapse_self node hI hn.of_append_left,
    collapse_disjoint node hI hn.disjoint.symm]
  rfl

theorem expand_lower_order {I J : List ℕ} {node : ℕ} (hnode : node ∉ J) :
    expand I node (node :: J) = I ++ J := by
  have hJ : expand I node J = J := expand_of_not_mem hnode
  simpa [expand] using congrArg (List.append I) hJ

theorem carrier_collapse_mem {I J : List ℕ} {node : ℕ} {bs : List (List ℕ)}
    (hI : I ≠ []) (hn : (I ++ J).Nodup) (hnode : node ∉ I ++ J)
    (hb : bs ∈ carrierBlockings I J) :
    bs.map (collapse I node) ∈ fourBlockings (node :: J) ∧
      (bs.map (collapse I node)).map (expand I node) = bs := by
  obtain ⟨hbs, hc⟩ := mem_carrierBlockings.1 hb
  obtain ⟨hl, hp, hr⟩ := mem_fourBlockings_iff.1 hbs
  have hflat : bs.flatten.Nodup := hr.nodup_iff.1 hn
  have hnf : node ∉ bs.flatten := fun h => hnode (hr.mem_iff.2 h)
  have hinv := expand_collapse_partition hI hflat hnf ((carrier_iff hl).1 hc)
  refine ⟨mem_fourBlockings_iff.2 ⟨by simp [hl], ?_, ?_⟩, hinv⟩
  · intro v hv hz
    obtain ⟨u, hu, he⟩ := List.mem_map.1 hv
    have hmem : expand I node (collapse I node u) ∈
        (bs.map (collapse I node)).map (expand I node) :=
      List.mem_map_of_mem (List.mem_map_of_mem hu)
    have hzero : ([] : List ℕ) ∈ bs := by
      rw [hinv] at hmem
      simpa [he, hz, expand] using hmem
    exact hp [] hzero rfl
  · rw [flatten_map_collapse]
    have hrot := rotated_filterMap hr (collapseLabel I node)
    change collapse I node (I ++ J) ~r collapse I node bs.flatten at hrot
    rw [collapse_order node hI hn] at hrot
    exact hrot

theorem lower_expand_mem {I J : List ℕ} {node : ℕ} {bs : List (List ℕ)}
    (hI : I ≠ []) (hn : (I ++ J).Nodup) (hnode : node ∉ I ++ J)
    (hb : bs ∈ fourBlockings (node :: J)) :
    bs.map (expand I node) ∈ carrierBlockings I J ∧
      (bs.map (expand I node)).map (collapse I node) = bs := by
  obtain ⟨hl, hp, hr⟩ := mem_fourBlockings_iff.1 hb
  have hnJ : node ∉ J := fun h => hnode (List.mem_append_right I h)
  have hmem : ∀ u ∈ bs, ∀ x ∈ u, x ∈ node :: J := fun u hu x hx =>
    hr.mem_iff.2 (List.mem_flatten.2 ⟨u, hu, hx⟩)
  have hinv : (bs.map (expand I node)).map (collapse I node) = bs := by
    rw [List.map_map]
    suffices he : bs.map (collapse I node ∘ expand I node) = bs.map id by simpa using he
    apply List.map_congr_left
    intro u hu
    exact collapse_expand_lower hI hn (hmem u hu)
  refine ⟨mem_carrierBlockings.2 ⟨mem_fourBlockings_iff.2 ⟨by simp [hl], ?_, ?_⟩, ?_⟩, hinv⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact expand_nonempty node hI (hp u hu)
  · rw [flatten_map_expand]
    have hrot := rotated_flatMap hr (fun x => if x = node then I else [x])
    change expand I node (node :: J) ~r expand I node bs.flatten at hrot
    rw [expand_lower_order hnJ] at hrot
    exact hrot
  · apply (carrier_iff (by simp [hl])).2
    have hnodeflat : node ∈ bs.flatten := hr.mem_iff.1 List.mem_cons_self
    obtain ⟨u, hu, hnu⟩ := List.mem_flatten.1 hnodeflat
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hnu
    refine ⟨expand I node (a ++ node :: b), List.mem_map_of_mem hu, ?_⟩
    refine ⟨expand I node a, expand I node b, ?_⟩
    simp [expand, List.append_assoc]

/-- Original literal proposed type, with no dynamical or factorization input.
The hypotheses on two hard blocks are retained; the proof only uses I nonempty.
The inverse expansion covers every lower distinguished start, including carriers
which cross the end/start of the original linear word. -/
theorem carrier_collapse_perm (I J : List ℕ) (node : ℕ)
    (hI : 2 ≤ I.length) (_hJ : 2 ≤ J.length) (hn : (I ++ J).Nodup)
    (hnode : node ∉ I ++ J) :
    List.Perm ((carrierBlockings I J).map (fun bs => bs.map (collapse I node)))
      (fourBlockings (node :: J)) := by
  have hIne : I ≠ [] := by intro h; simp [h] at hI
  have hnoduplower : (node :: J).Nodup := List.nodup_cons.2
    ⟨fun h => hnode (List.mem_append_right I h), hn.of_append_right⟩
  have hncarrier : (carrierBlockings I J).Nodup :=
    (fourBlockings_nodup hn).filter _
  have hnmap : ((carrierBlockings I J).map (fun bs => bs.map (collapse I node))).Nodup := by
    apply hncarrier.map_on
    intro a ha b hb he
    have ha' := (carrier_collapse_mem hIne hn hnode ha).2
    have hb' := (carrier_collapse_mem hIne hn hnode hb).2
    have hh := congrArg (List.map (expand I node)) he
    simpa only [ha', hb'] using hh
  apply (List.perm_ext_iff_of_nodup hnmap (fourBlockings_nodup hnoduplower)).2
  intro bs
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact (carrier_collapse_mem hIne hn hnode ha).1
  · intro h
    obtain ⟨ha, he⟩ := lower_expand_mem hIne hn hnode h
    exact List.mem_map.2 ⟨bs.map (expand I node), ha, he⟩

end YMEYM.ActualF4PartitionCollapse283
