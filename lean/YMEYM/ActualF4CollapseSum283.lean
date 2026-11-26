/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-f4-partition-collapse-283-20261002/ActualF4CollapseSum283.lean`.
Original SHA-256 `d41b5ac66dd3ea58b672f7e12643a7567437fb4f8fba8c25b3bf03f14a5f027e`. -/
import YMEYM.ActualF4CarrierSupport283

/-! Four distinguished starts and literal /4 sum reindexing.
These identities only rearrange the actual275 block list; the genuine field of
an expanded carrier is retained.  No cut residue or collapsed-field law is claimed. -/
set_option autoImplicit false

namespace YMEYM.ActualF4PartitionCollapse283
open YMEYM.TensorGenerators275

theorem fourBlocking_blocks_nodup {w : List ℕ} {bs : List (List ℕ)}
    (hn : w.Nodup) (hb : bs ∈ fourBlockings w) : bs.Nodup := by
  obtain ⟨_, hp, hr⟩ := mem_fourBlockings_iff.1 hb
  have hd := (List.nodup_flatten.1 (hr.nodup_iff.1 hn)).2
  apply hd.imp_of_mem
  intro b c hb _ hc he
  subst c
  have hm := List.head_mem (hp b hb)
  exact List.disjoint_left.1 hc hm hm

theorem fourBlocking_rotate {w : List ℕ} {bs : List (List ℕ)}
    (hb : bs ∈ fourBlockings w) (r : ℕ) : bs.rotate r ∈ fourBlockings w := by
  obtain ⟨hl, hp, hr⟩ := mem_fourBlockings_iff.1 hb
  apply mem_fourBlockings_iff.2
  refine ⟨by simp [hl], fun b hb => hp b (List.mem_rotate.1 hb), ?_⟩
  have hh : bs ~r bs.rotate r := ⟨r, rfl⟩
  have hf := rotated_flatMap hh (fun b => b)
  have hf' : bs.flatten ~r (bs.rotate r).flatten := by
    simpa only [List.flatMap, List.map_id'] using hf
  exact hr.trans hf'

theorem carrier_rotate_iff {I : List ℕ} {bs : List (List ℕ)}
    (hl : bs.length = 4) (r : ℕ) : carrier I (bs.rotate r) ↔ carrier I bs := by
  rw [carrier_iff (by simp [hl]), carrier_iff hl]
  simp only [List.mem_rotate]

/-- Every carrier partition has exactly four distinct ordered block starts, all
present once in the actual carrier list.  No multiplicity is divided out here. -/
theorem carrier_four_starts {I J : List ℕ} {bs : List (List ℕ)}
    (hn : (I ++ J).Nodup) (hb : bs ∈ carrierBlockings I J) :
    ((List.range 4).map bs.rotate).length = 4 ∧
      ((List.range 4).map bs.rotate).Nodup ∧
      ∀ a ∈ (List.range 4).map bs.rotate, a ∈ carrierBlockings I J := by
  obtain ⟨hb', hc⟩ := mem_carrierBlockings.1 hb
  have hl := (mem_fourBlockings_iff.1 hb').1
  have hnbs := fourBlocking_blocks_nodup hn hb'
  refine ⟨by simp, ?_, ?_⟩
  · apply (show (List.range 4).Nodup from List.nodup_range).map_on
    intro r hr s hs he
    have hrl : r < bs.length := by simpa [hl] using List.mem_range.1 hr
    have hsl : s < bs.length := by simpa [hl] using List.mem_range.1 hs
    have hne : bs ≠ [] := by intro h; simp [h] at hl
    have hm := hnbs.rotate_congr hne r s he
    simpa [Nat.mod_eq_of_lt hrl, Nat.mod_eq_of_lt hsl] using hm
  · intro a ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 ha
    exact mem_carrierBlockings.2 ⟨fourBlocking_rotate hb' r, (carrier_rotate_iff hl r).2 hc⟩

theorem literal_carrier_collapse_perm (I J : List ℕ) (node : ℕ)
    (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length) (hn : (I ++ J).Nodup)
    (hnode : node ∉ I ++ J) :
    let collapseWord : List ℕ → List ℕ := fun u => u.filterMap (fun x =>
      if x = I.headD 0 then some node else if x ∈ I then none else some x)
    List.Perm
      (((fourBlockings (I ++ J)).filter (fun bs =>
        decide (∃ slot : Fin 4, I <:+: blockAt bs slot))).map (fun bs => bs.map collapseWord))
      (fourBlockings (node :: J)) := by
  exact carrier_collapse_perm I J node hI hJ hn hnode

theorem carrier_expansion_perm (I J : List ℕ) (node : ℕ)
    (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length) (hn : (I ++ J).Nodup)
    (hnode : node ∉ I ++ J) :
    List.Perm (carrierBlockings I J)
      ((fourBlockings (node :: J)).map (fun bs => bs.map (expand I node))) := by
  have hIne : I ≠ [] := by intro h; simp [h] at hI
  have hp := (carrier_collapse_perm I J node hI hJ hn hnode).map
    (fun bs => bs.map (expand I node))
  have he : ((carrierBlockings I J).map (fun bs => bs.map (collapse I node))).map
      (fun bs => bs.map (expand I node)) = carrierBlockings I J := by
    rw [List.map_map]
    suffices he' : (carrierBlockings I J).map
        ((fun bs => bs.map (expand I node)) ∘ (fun bs => bs.map (collapse I node))) =
        (carrierBlockings I J).map id by simpa using he'
    apply List.map_congr_left
    intro bs hb
    exact (carrier_collapse_mem hIne hn hnode hb).2
  rw [he] at hp
  exact hp

theorem carrier_collapse_sum {M : Type*} [AddCommMonoid M] (F : List (List ℕ) → M)
    (I J : List ℕ) (node : ℕ) (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length)
    (hn : (I ++ J).Nodup) (hnode : node ∉ I ++ J) :
    ((carrierBlockings I J).map (fun bs => F (bs.map (collapse I node)))).sum =
      ((fourBlockings (node :: J)).map F).sum := by
  simpa only [List.map_map, Function.comp_def] using
    ((carrier_collapse_perm I J node hI hJ hn hnode).map F).sum_eq

theorem carrier_expansion_sum {M : Type*} [AddCommMonoid M] (F : List (List ℕ) → M)
    (I J : List ℕ) (node : ℕ) (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length)
    (hn : (I ++ J).Nodup) (hnode : node ∉ I ++ J) :
    ((carrierBlockings I J).map F).sum =
      ((fourBlockings (node :: J)).map (fun bs => F (bs.map (expand I node)))).sum := by
  simpa only [List.map_map, Function.comp_def] using
    ((carrier_expansion_perm I J node hI hJ hn hnode).map F).sum_eq

/-- The original /4 is kept verbatim.  This is the lower F4 block sum evaluated
on collapsed words, with arbitrary actual275 tensor inputs. -/
theorem collapsed_carrier_f4_sum {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (p e : ℕ → σ → K) (I J : List ℕ) (node : ℕ)
    (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length) (hn : (I ++ J).Nodup)
    (hnode : node ∉ I ++ J) :
    ((carrierBlockings I J).map (fun bs =>
      t8F (blockFields G p e (bs.map (collapse I node))) / 4)).sum =
      f4Amp G p e (node :: J) := by
  exact carrier_collapse_sum (fun bs => t8F (blockFields G p e bs) / 4)
    I J node hI hJ hn hnode

/-- Reindex the genuine original carrier contribution, retaining the real field
of each expanded word.  No collapsed-current or residue formula is substituted. -/
theorem actual_carrier_f4_sum_expand {K σ : Type*} [Field K] [Fintype σ]
    (G : Matrix σ σ K) (p e : ℕ → σ → K) (I J : List ℕ) (node : ℕ)
    (hI : 2 ≤ I.length) (hJ : 2 ≤ J.length) (hn : (I ++ J).Nodup)
    (hnode : node ∉ I ++ J) :
    ((carrierBlockings I J).map (fun bs => t8F (blockFields G p e bs) / 4)).sum =
      ((fourBlockings (node :: J)).map (fun bs =>
        t8F (blockFields G p e (bs.map (expand I node))) / 4)).sum := by
  exact carrier_expansion_sum (fun bs => t8F (blockFields G p e bs) / 4)
    I J node hI hJ hn hnode

theorem carrier_two_leg_side_empty (I J : List ℕ) (node : ℕ)
    (hI : 2 ≤ I.length) (hJ : J.length = 2) (hn : (I ++ J).Nodup)
    (hnode : node ∉ I ++ J) : carrierBlockings I J = [] := by
  have hp := carrier_collapse_perm I J node hI (by omega) hn hnode
  have hlower : fourBlockings (node :: J) = [] :=
    YMEYM.TensorSeeds275.fourBlockings_eq_nil (by simp [hJ])
  have hl := hp.length_eq
  rw [hlower] at hl
  simp only [List.length_map, List.length_nil] at hl
  exact List.eq_nil_of_length_eq_zero hl

end YMEYM.ActualF4PartitionCollapse283
