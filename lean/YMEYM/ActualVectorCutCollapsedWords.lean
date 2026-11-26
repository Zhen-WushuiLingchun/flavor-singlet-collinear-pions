/- Declaration-level migrated copy (all declarations retained) from `formal/continuations/actual-vector-cut-collapsed-20261002/ActualVectorCutCollapsedWords.lean`.
Original SHA-256 `70708a20763b9528222cc65a9c65e65c069bf873ad85b1dd6dce78ae2ee77d18`. -/
import YMEYM.ActualVectorCutSewing

/-!
# Ordered cut-block contraction for the literal BG recursion

The contraction keeps the first label of a distinct cut word, relabels it
as the internal node, and deletes the remaining cut labels. Expansion is
its exact inverse on a word containing the whole cut block, or on a word
disjoint from that block. No momentum-distinctness assumption is made.
-/

set_option autoImplicit false

namespace YMEYM.ActualVectorCutCollapsedWords

open TensorGenerators275

def contract (head : Nat) (tail : List Nat) (node : Nat) (w : List Nat) : List Nat :=
  (w.filter fun a => decide (a ∉ tail)).map fun a => if a = head then node else a

def expand (I : List Nat) (node : Nat) (w : List Nat) : List Nat :=
  w.flatMap fun a => if a = node then I else [a]

theorem contract_append (head node : Nat) (tail u v : List Nat) :
    contract head tail node (u ++ v) = contract head tail node u ++ contract head tail node v := by
  simp only [contract, List.filter_append, List.map_append]

theorem expand_append (I : List Nat) (node : Nat) (u v : List Nat) :
    expand I node (u ++ v) = expand I node u ++ expand I node v := by
  simp only [expand, List.flatMap_append]

theorem expand_singleton_node (I : List Nat) (node : Nat) : expand I node [node] = I := by
  simp [expand]

theorem expand_eq_of_node_notMem (I : List Nat) {node : Nat} {w : List Nat}
    (hn : node ∉ w) : expand I node w = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : a ≠ node := by intro h; subst a; exact hn (by simp)
    have hw : node ∉ w := fun h => hn (by simp [h])
    simp only [expand, List.flatMap_cons, ite_eq_right ha, List.singleton_append]
    change a :: expand I node w = a :: w
    rw [ih hw]

theorem contract_cut (head node : Nat) (tail : List Nat) (hh : head ∉ tail) :
    contract head tail node (head :: tail) = [node] := by
  simp [contract, hh]

theorem contract_eq_of_outside (head node : Nat) (tail : List Nat) {w : List Nat}
    (hout : ∀ a ∈ w, a ∉ head :: tail) : contract head tail node w = w := by
  have hf : w.filter (fun a => decide (a ∉ tail)) = w := by
    apply List.filter_eq_self.mpr
    intro a ha
    have ht : a ∉ tail := fun h => hout a ha (by simp [h])
    simpa using ht
  rw [contract, hf]
  calc
    w.map (fun a => if a = head then node else a) = w.map id := by
      apply List.map_congr_left
      intro a ha
      have hh : a ≠ head := by intro h; subst a; exact hout head ha (by simp)
      exact ite_eq_right hh
    _ = w := List.map_id w

theorem expand_contract_outside (head node : Nat) (tail : List Nat) {w : List Nat}
    (hout : ∀ a ∈ w, a ∉ head :: tail) (hn : node ∉ w) :
    expand (head :: tail) node (contract head tail node w) = w := by
  rw [contract_eq_of_outside head node tail hout]
  exact expand_eq_of_node_notMem _ hn

theorem outside_of_nodup_sandwich {l I r : List Nat} (h : (l ++ I ++ r).Nodup) :
    (∀ a ∈ l, a ∉ I) ∧ (∀ a ∈ r, a ∉ I) := by
  have hL := (List.nodup_append'.mp (List.nodup_append'.mp h).1).2.2
  have hR := (List.nodup_append'.mp h).2.2
  constructor
  · intro a ha hi
    exact (List.disjoint_left.mp hL) ha hi
  · intro a ha hi
    exact (List.disjoint_left.mp hR) (by simp [hi]) ha

theorem contract_of_infix {head node : Nat} {tail w : List Nat}
    (hd : w.Nodup) (hn : node ∉ w) (hi : head :: tail <:+: w) :
    expand (head :: tail) node (contract head tail node w) = w ∧
      contract head tail node w ≠ [] ∧ node ∈ contract head tail node w := by
  obtain ⟨l, r, rfl⟩ := hi
  have hI : (head :: tail).Nodup :=
    (List.nodup_append'.mp (List.nodup_append'.mp hd).1).2.1
  have hh : head ∉ tail := (List.nodup_cons.mp hI).1
  obtain ⟨hl, hr⟩ := outside_of_nodup_sandwich hd
  have hnL : node ∉ l := fun h => hn (by simp [h])
  have hnR : node ∉ r := fun h => hn (by simp [h])
  have hc : contract head tail node (l ++ (head :: tail) ++ r) = l ++ [node] ++ r := by
    rw [contract_append, contract_append, contract_eq_of_outside head node tail hl,
      contract_cut head node tail hh, contract_eq_of_outside head node tail hr]
  rw [hc]
  constructor
  · rw [expand_append, expand_append, expand_eq_of_node_notMem _ hnL,
      expand_singleton_node, expand_eq_of_node_notMem _ hnR]
  · constructor
    · simp
    · simp

theorem contract_length_of_infix {head node : Nat} {tail w : List Nat}
    (hd : w.Nodup) (hi : head :: tail <:+: w) :
    (contract head tail node w).length + (head :: tail).length = w.length + 1 := by
  obtain ⟨l,r,rfl⟩ := hi
  have hI : (head :: tail).Nodup :=
    (List.nodup_append'.mp (List.nodup_append'.mp hd).1).2.1
  obtain ⟨hl,hr⟩ := outside_of_nodup_sandwich hd
  rw [contract_append, contract_append, contract_eq_of_outside head node tail hl,
    contract_cut head node tail (List.nodup_cons.mp hI).1,
    contract_eq_of_outside head node tail hr]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem contract_nodup {head node : Nat} {tail w : List Nat}
    (hd : w.Nodup) (hn : node ∉ w) : (contract head tail node w).Nodup := by
  unfold contract
  apply (hd.filter (fun a => decide (a ∉ tail))).map_on
  intro a ha b hb hab
  have haw : a ∈ w := (List.mem_filter.mp ha).1
  have hbw : b ∈ w := (List.mem_filter.mp hb).1
  by_cases hha : a = head
  · by_cases hhb : b = head
    · exact hha.trans hhb.symm
    · have hnb : node = b := by simpa [hha,hhb] using hab
      exact False.elim (hn (hnb.symm ▸ hbw))
  · by_cases hhb : b = head
    · have hna : a = node := by simpa [hha,hhb] using hab
      exact False.elim (hn (hna ▸ haw))
    · simpa [hha,hhb] using hab

theorem outside_of_disjoint_cut {I u v : List Nat} (hd : List.Disjoint u v)
    (hi : I <:+: u) : ∀ a ∈ v, a ∉ I := by
  intro a hv hI
  exact (List.disjoint_left.mp hd) (hi.sublist.subset hI) hv

def Good2 (I : List Nat) (xy : List Nat × List Nat) : Prop :=
  I <:+: xy.1 ∨ I <:+: xy.2

instance good2Decidable (I : List Nat) : DecidablePred (Good2 I) := by
  intro xy
  unfold Good2
  infer_instance

theorem good2_contract_parts {head node : Nat} {tail : List Nat}
    {x y : List Nat} (hd : (x ++ y).Nodup) (hn : node ∉ x ++ y)
    (hx : x ≠ []) (hy : y ≠ []) (hg : Good2 (head :: tail) (x,y)) :
    expand (head :: tail) node (contract head tail node x) = x ∧
    expand (head :: tail) node (contract head tail node y) = y ∧
    contract head tail node x ≠ [] ∧ contract head tail node y ≠ [] := by
  have hdx : x.Nodup := (List.nodup_append'.mp hd).1
  have hdy : y.Nodup := (List.nodup_append'.mp hd).2.1
  have hdis : List.Disjoint x y := (List.nodup_append'.mp hd).2.2
  have hnx : node ∉ x := fun h => hn (by simp [h])
  have hny : node ∉ y := fun h => hn (by simp [h])
  rcases hg with hi | hi
  · obtain ⟨hex, hne, _⟩ := contract_of_infix hdx hnx hi
    have hout := outside_of_disjoint_cut hdis hi
    have hcy := contract_eq_of_outside head node tail hout
    exact ⟨hex, expand_contract_outside head node tail hout hny, hne, by rwa [hcy]⟩
  · obtain ⟨hex, hne, _⟩ := contract_of_infix hdy hny hi
    have hout := outside_of_disjoint_cut hdis.symm hi
    have hcx := contract_eq_of_outside head node tail hout
    exact ⟨expand_contract_outside head node tail hout hnx, hex, by rwa [hcx], hne⟩

theorem good2_contract_mem {head node : Nat} {tail w : List Nat}
    (hd : w.Nodup) (hn : node ∉ w) {xy : List Nat × List Nat}
    (hs : xy ∈ splits2 w) (hg : Good2 (head :: tail) xy) :
    (contract head tail node xy.1, contract head tail node xy.2) ∈
      splits2 (contract head tail node w) := by
  obtain ⟨hcat,hx,hy⟩ := mem_splits2.mp hs
  have hdxy : (xy.1 ++ xy.2).Nodup := by rwa [hcat]
  have hnxy : node ∉ xy.1 ++ xy.2 := by rwa [hcat]
  obtain ⟨_,_,hcx,hcy⟩ := good2_contract_parts hdxy hnxy hx hy hg
  exact mem_splits2.mpr ⟨by rw [← contract_append, hcat], hcx, hcy⟩

theorem alphabet_contract (head node : Nat) (tail w : List Nat) :
    ∀ a ∈ contract head tail node w, a = node ∨ a ∉ head :: tail := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hbt : b ∉ tail := by simpa using (List.mem_filter.mp hb).2
  by_cases hbh : b = head
  · simp [hbh]
  · right
    simpa [hbh] using And.intro hbh hbt

theorem contract_expand {head node : Nat} {tail w : List Nat} (hh : head ∉ tail)
    (ha : ∀ a ∈ w, a = node ∨ a ∉ head :: tail) :
    contract head tail node (expand (head :: tail) node w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hw := ih (fun b hb => ha b (List.mem_cons_of_mem a hb))
    rw [show a :: w = [a] ++ w from rfl, expand_append, contract_append, hw]
    by_cases han : a = node
    · subst a
      rw [expand_singleton_node, contract_cut _ _ _ hh]
    · have hout : a ∉ head :: tail := (ha a (by simp)).resolve_left han
      have hna : node ∉ [a] := by simpa [eq_comm] using han
      rw [expand_eq_of_node_notMem _ hna]
      rw [contract_eq_of_outside head node tail (by simpa using hout)]

theorem expand_eq_nil_iff (I : List Nat) (node : Nat) (hI : I ≠ []) (w : List Nat) :
    expand I node w = [] ↔ w = [] := by
  cases w with
  | nil => simp [expand]
  | cons a w =>
    by_cases ha : a = node
    · simp [expand, ha, hI]
    · simp [expand, ha]

theorem cut_infix_expand_of_node_mem (I : List Nat) (node : Nat) {w : List Nat}
    (hn : node ∈ w) : I <:+: expand I node w := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hn
  refine ⟨expand I node l, expand I node r, ?_⟩
  simp [expand]

theorem expanded_split2_good {head node : Nat} {tail w : List Nat}
    (hd : w.Nodup) (hn : node ∉ w) (hi : head :: tail <:+: w)
    {xy : List Nat × List Nat} (hs : xy ∈ splits2 (contract head tail node w)) :
    (expand (head :: tail) node xy.1, expand (head :: tail) node xy.2) ∈ splits2 w ∧
      Good2 (head :: tail) (expand (head :: tail) node xy.1, expand (head :: tail) node xy.2) := by
  obtain ⟨hcat,hx,hy⟩ := mem_splits2.mp hs
  obtain ⟨hew,_,hm⟩ := contract_of_infix hd hn hi
  constructor
  · apply mem_splits2.mpr
    refine ⟨?_,?_,?_⟩
    · rw [← expand_append, hcat, hew]
    · exact fun h => hx ((expand_eq_nil_iff _ node (by simp) xy.1).mp h)
    · exact fun h => hy ((expand_eq_nil_iff _ node (by simp) xy.2).mp h)
  · rw [← hcat, List.mem_append] at hm
    rcases hm with hm | hm
    · exact Or.inl (cut_infix_expand_of_node_mem _ node hm)
    · exact Or.inr (cut_infix_expand_of_node_mem _ node hm)

theorem sum_good2 {M : Type*} [AddCommMonoid M]
    {head node : Nat} {tail w : List Nat} (hd : w.Nodup) (hn : node ∉ w)
    (hi : head :: tail <:+: w) (f : List Nat × List Nat → M) :
    ∑ xy ∈ (splits2 w).toFinset.filter (Good2 (head :: tail)), f xy =
      ∑ xy ∈ (splits2 (contract head tail node w)).toFinset,
        f (expand (head :: tail) node xy.1, expand (head :: tail) node xy.2) := by
  classical
  have hh : head ∉ tail := (List.nodup_cons.mp (hi.nodup hd)).1
  let c := fun (xy : List Nat × List Nat) =>
    (contract head tail node xy.1, contract head tail node xy.2)
  let e := fun (xy : List Nat × List Nat) =>
    (expand (head :: tail) node xy.1, expand (head :: tail) node xy.2)
  apply Finset.sum_nbij' c e
  · intro xy hxy
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hxy
    exact List.mem_toFinset.mpr (good2_contract_mem hd hn (List.mem_toFinset.mp hm) hg)
  · intro xy hxy
    obtain ⟨hm,hg⟩ := expanded_split2_good hd hn hi (List.mem_toFinset.mp hxy)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,hg⟩
  · intro xy hxy
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hcat,hx,hy⟩ := mem_splits2.mp (List.mem_toFinset.mp hm)
    obtain ⟨he1,he2,_,_⟩ := good2_contract_parts (by rwa [hcat]) (by rwa [hcat]) hx hy hg
    exact Prod.ext he1 he2
  · intro xy hxy
    obtain ⟨hx,hy⟩ := TensorSpecialization281.infix_of_mem_splits2 (List.mem_toFinset.mp hxy)
    apply Prod.ext
    · exact contract_expand hh (fun a ha => alphabet_contract head node tail w a (hx.sublist.subset ha))
    · exact contract_expand hh (fun a ha => alphabet_contract head node tail w a (hy.sublist.subset ha))
  · intro xy hxy
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hcat,hx,hy⟩ := mem_splits2.mp (List.mem_toFinset.mp hm)
    obtain ⟨he1,he2,_,_⟩ := good2_contract_parts (by rwa [hcat]) (by rwa [hcat]) hx hy hg
    change f xy = f (expand (head :: tail) node (contract head tail node xy.1),
      expand (head :: tail) node (contract head tail node xy.2))
    rw [he1,he2]

theorem splits2_nodup (w : List Nat) : (splits2 w).Nodup := by
  unfold splits2
  apply (show (List.range (w.length - 1)).Nodup from List.nodup_range).map_on
  intro i hi j hj hij
  have hiw : i + 1 ≤ w.length := by have h := List.mem_range.mp hi; omega
  have hjw : j + 1 ≤ w.length := by have h := List.mem_range.mp hj; omega
  have hlen := congrArg (fun (xy : List Nat × List Nat) => xy.1.length) hij
  simp only [List.length_take, Nat.min_eq_left hiw, Nat.min_eq_left hjw] at hlen
  omega

theorem splits3_nodup (w : List Nat) : (splits3 w).Nodup := by
  unfold splits3
  apply List.nodup_flatMap.mpr
  constructor
  · intro xy hxy
    apply (splits2_nodup xy.2).map
    intro yz yz' heq
    exact congrArg Prod.snd heq
  · apply (splits2_nodup w).imp_of_mem
    intro xy xy' hxy hxy' hne
    apply List.disjoint_left.mpr
    intro xyz hxyz hxyz'
    obtain ⟨yz,_,hyz⟩ := List.mem_map.mp hxyz
    obtain ⟨yz',_,hyz'⟩ := List.mem_map.mp hxyz'
    have hx : xy.1 = xy'.1 := (congrArg Prod.fst hyz).trans (congrArg Prod.fst hyz').symm
    apply hne
    apply Prod.ext hx
    have hcat := (mem_splits2.mp hxy).1
    have hcat' := (mem_splits2.mp hxy').1
    rw [← hx] at hcat'
    exact List.append_inj_right (hcat.trans hcat'.symm) rfl

def Good3 (I : List Nat) (xyz : List Nat × List Nat × List Nat) : Prop :=
  I <:+: xyz.1 ∨ I <:+: xyz.2.1 ∨ I <:+: xyz.2.2

instance good3Decidable (I : List Nat) : DecidablePred (Good3 I) := by
  intro xyz
  unfold Good3
  infer_instance

theorem good3_contract_parts {head node : Nat} {tail x y z : List Nat}
    (hd : (x ++ y ++ z).Nodup) (hn : node ∉ x ++ y ++ z)
    (hx : x ≠ []) (hy : y ≠ []) (hz : z ≠ []) (hg : Good3 (head :: tail) (x,y,z)) :
    expand (head :: tail) node (contract head tail node x) = x ∧
    expand (head :: tail) node (contract head tail node y) = y ∧
    expand (head :: tail) node (contract head tail node z) = z ∧
    contract head tail node x ≠ [] ∧ contract head tail node y ≠ [] ∧
      contract head tail node z ≠ [] := by
  have hdxy := (List.nodup_append'.mp hd).1
  have hdx : x.Nodup := (List.nodup_append'.mp hdxy).1
  have hdy : y.Nodup := (List.nodup_append'.mp hdxy).2.1
  have hdz : z.Nodup := (List.nodup_append'.mp hd).2.1
  have hdxy' : List.Disjoint x y := (List.nodup_append'.mp hdxy).2.2
  have hdxyz : List.Disjoint (x ++ y) z := (List.nodup_append'.mp hd).2.2
  have hdxz : List.Disjoint x z := List.disjoint_left.mpr fun a ha hz =>
    (List.disjoint_left.mp hdxyz) (by simp [ha]) hz
  have hdyz : List.Disjoint y z := List.disjoint_left.mpr fun a ha hz =>
    (List.disjoint_left.mp hdxyz) (by simp [ha]) hz
  have hnx : node ∉ x := fun h => hn (by simp [h])
  have hny : node ∉ y := fun h => hn (by simp [h])
  have hnz : node ∉ z := fun h => hn (by simp [h])
  rcases hg with hi | hi | hi
  · obtain ⟨hex,hne,_⟩ := contract_of_infix hdx hnx hi
    have outy := outside_of_disjoint_cut hdxy' hi
    have outz := outside_of_disjoint_cut hdxz hi
    have hcy := contract_eq_of_outside head node tail outy
    have hcz := contract_eq_of_outside head node tail outz
    exact ⟨hex,expand_contract_outside head node tail outy hny,
      expand_contract_outside head node tail outz hnz,hne,by rwa [hcy],by rwa [hcz]⟩
  · obtain ⟨hex,hne,_⟩ := contract_of_infix hdy hny hi
    have outx := outside_of_disjoint_cut hdxy'.symm hi
    have outz := outside_of_disjoint_cut hdyz hi
    have hcx := contract_eq_of_outside head node tail outx
    have hcz := contract_eq_of_outside head node tail outz
    exact ⟨expand_contract_outside head node tail outx hnx,hex,
      expand_contract_outside head node tail outz hnz,by rwa [hcx],hne,by rwa [hcz]⟩
  · obtain ⟨hex,hne,_⟩ := contract_of_infix hdz hnz hi
    have outx := outside_of_disjoint_cut hdxz.symm hi
    have outy := outside_of_disjoint_cut hdyz.symm hi
    have hcx := contract_eq_of_outside head node tail outx
    have hcy := contract_eq_of_outside head node tail outy
    exact ⟨expand_contract_outside head node tail outx hnx,
      expand_contract_outside head node tail outy hny,hex,by rwa [hcx],by rwa [hcy],hne⟩

theorem good3_contract_mem {head node : Nat} {tail w : List Nat}
    (hd : w.Nodup) (hn : node ∉ w) {xyz : List Nat × List Nat × List Nat}
    (hs : xyz ∈ splits3 w) (hg : Good3 (head :: tail) xyz) :
    (contract head tail node xyz.1, contract head tail node xyz.2.1,
      contract head tail node xyz.2.2) ∈ splits3 (contract head tail node w) := by
  obtain ⟨hcat,hx,hy,hz⟩ := mem_splits3.mp hs
  have hdxyz : (xyz.1 ++ xyz.2.1 ++ xyz.2.2).Nodup := by rwa [hcat]
  have hnxyz : node ∉ xyz.1 ++ xyz.2.1 ++ xyz.2.2 := by rwa [hcat]
  obtain ⟨_,_,_,hcx,hcy,hcz⟩ := good3_contract_parts hdxyz hnxyz hx hy hz hg
  exact mem_splits3.mpr ⟨by rw [← contract_append, ← contract_append, hcat],hcx,hcy,hcz⟩

theorem expanded_split3_good {head node : Nat} {tail w : List Nat}
    (hd : w.Nodup) (hn : node ∉ w) (hi : head :: tail <:+: w)
    {xyz : List Nat × List Nat × List Nat}
    (hs : xyz ∈ splits3 (contract head tail node w)) :
    (expand (head :: tail) node xyz.1, expand (head :: tail) node xyz.2.1,
      expand (head :: tail) node xyz.2.2) ∈ splits3 w ∧
      Good3 (head :: tail) (expand (head :: tail) node xyz.1,
        expand (head :: tail) node xyz.2.1,expand (head :: tail) node xyz.2.2) := by
  obtain ⟨hcat,hx,hy,hz⟩ := mem_splits3.mp hs
  obtain ⟨hew,_,hm⟩ := contract_of_infix hd hn hi
  constructor
  · apply mem_splits3.mpr
    refine ⟨?_,?_,?_,?_⟩
    · rw [← expand_append, ← expand_append, hcat, hew]
    · exact fun h => hx ((expand_eq_nil_iff _ node (by simp) xyz.1).mp h)
    · exact fun h => hy ((expand_eq_nil_iff _ node (by simp) xyz.2.1).mp h)
    · exact fun h => hz ((expand_eq_nil_iff _ node (by simp) xyz.2.2).mp h)
  · rw [← hcat] at hm
    simp only [List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact Or.inl (cut_infix_expand_of_node_mem _ node hm)
    · exact Or.inr (Or.inl (cut_infix_expand_of_node_mem _ node hm))
    · exact Or.inr (Or.inr (cut_infix_expand_of_node_mem _ node hm))

theorem sum_good3 {M : Type*} [AddCommMonoid M]
    {head node : Nat} {tail w : List Nat} (hd : w.Nodup) (hn : node ∉ w)
    (hi : head :: tail <:+: w) (f : List Nat × List Nat × List Nat → M) :
    ∑ xyz ∈ (splits3 w).toFinset.filter (Good3 (head :: tail)), f xyz =
      ∑ xyz ∈ (splits3 (contract head tail node w)).toFinset,
        f (expand (head :: tail) node xyz.1, expand (head :: tail) node xyz.2.1,
          expand (head :: tail) node xyz.2.2) := by
  classical
  have hh : head ∉ tail := (List.nodup_cons.mp (hi.nodup hd)).1
  let c := fun (xyz : List Nat × List Nat × List Nat) =>
    (contract head tail node xyz.1, contract head tail node xyz.2.1,contract head tail node xyz.2.2)
  let e := fun (xyz : List Nat × List Nat × List Nat) =>
    (expand (head :: tail) node xyz.1, expand (head :: tail) node xyz.2.1,
      expand (head :: tail) node xyz.2.2)
  apply Finset.sum_nbij' c e
  · intro xyz hxyz
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hxyz
    exact List.mem_toFinset.mpr (good3_contract_mem hd hn (List.mem_toFinset.mp hm) hg)
  · intro xyz hxyz
    obtain ⟨hm,hg⟩ := expanded_split3_good hd hn hi (List.mem_toFinset.mp hxyz)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,hg⟩
  · intro xyz hxyz
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hxyz
    obtain ⟨hcat,hx,hy,hz⟩ := mem_splits3.mp (List.mem_toFinset.mp hm)
    obtain ⟨he1,he2,he3,_,_,_⟩ :=
      good3_contract_parts (by rwa [hcat]) (by rwa [hcat]) hx hy hz hg
    exact Prod.ext he1 (Prod.ext he2 he3)
  · intro xyz hxyz
    obtain ⟨hx,hy,hz⟩ := TensorSpecialization281.infix_of_mem_splits3 (List.mem_toFinset.mp hxyz)
    apply Prod.ext
    · exact contract_expand hh (fun a ha => alphabet_contract head node tail w a (hx.sublist.subset ha))
    · apply Prod.ext
      · exact contract_expand hh (fun a ha => alphabet_contract head node tail w a (hy.sublist.subset ha))
      · exact contract_expand hh (fun a ha => alphabet_contract head node tail w a (hz.sublist.subset ha))
  · intro xyz hxyz
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hxyz
    obtain ⟨hcat,hx,hy,hz⟩ := mem_splits3.mp (List.mem_toFinset.mp hm)
    obtain ⟨he1,he2,he3,_,_,_⟩ :=
      good3_contract_parts (by rwa [hcat]) (by rwa [hcat]) hx hy hz hg
    change f xyz = f (expand (head :: tail) node (contract head tail node xyz.1),
      expand (head :: tail) node (contract head tail node xyz.2.1),
      expand (head :: tail) node (contract head tail node xyz.2.2))
    rw [he1,he2,he3]

/-- Reindex directly to the contracted binary blocks. -/
theorem sum_good2_contract {M : Type*} [AddCommMonoid M]
    {head node : Nat} {tail w : List Nat} (hd : w.Nodup) (hn : node ∉ w)
    (hi : head :: tail <:+: w) (f : List Nat × List Nat → M) :
    ∑ xy ∈ (splits2 w).toFinset.filter (Good2 (head :: tail)),
      f (contract head tail node xy.1, contract head tail node xy.2) =
      ∑ xy ∈ (splits2 (contract head tail node w)).toFinset, f xy := by
  classical
  rw [sum_good2 hd hn hi]
  apply Finset.sum_congr rfl
  intro xy hxy
  obtain ⟨hx,hy⟩ := TensorSpecialization281.infix_of_mem_splits2 (List.mem_toFinset.mp hxy)
  have hh : head ∉ tail := (List.nodup_cons.mp (hi.nodup hd)).1
  have hcx := contract_expand hh
    (fun a ha => alphabet_contract head node tail w a (hx.sublist.subset ha))
  have hcy := contract_expand hh
    (fun a ha => alphabet_contract head node tail w a (hy.sublist.subset ha))
  rw [hcx,hcy]

/-- Reindex directly to the contracted ternary blocks. -/
theorem sum_good3_contract {M : Type*} [AddCommMonoid M]
    {head node : Nat} {tail w : List Nat} (hd : w.Nodup) (hn : node ∉ w)
    (hi : head :: tail <:+: w) (f : List Nat × List Nat × List Nat → M) :
    ∑ xyz ∈ (splits3 w).toFinset.filter (Good3 (head :: tail)),
      f (contract head tail node xyz.1, contract head tail node xyz.2.1,
        contract head tail node xyz.2.2) =
      ∑ xyz ∈ (splits3 (contract head tail node w)).toFinset, f xyz := by
  classical
  rw [sum_good3 hd hn hi]
  apply Finset.sum_congr rfl
  intro xyz hxyz
  obtain ⟨hx,hy,hz⟩ := TensorSpecialization281.infix_of_mem_splits3 (List.mem_toFinset.mp hxyz)
  have hh : head ∉ tail := (List.nodup_cons.mp (hi.nodup hd)).1
  have hcx := contract_expand hh
    (fun a ha => alphabet_contract head node tail w a (hx.sublist.subset ha))
  have hcy := contract_expand hh
    (fun a ha => alphabet_contract head node tail w a (hy.sublist.subset ha))
  have hcz := contract_expand hh
    (fun a ha => alphabet_contract head node tail w a (hz.sublist.subset ha))
  rw [hcx,hcy,hcz]

theorem expand_length_ge (I : List Nat) (node : Nat) (hI : I ≠ []) (w : List Nat) :
    w.length ≤ (expand I node w).length := by
  induction w with
  | nil => simp [expand]
  | cons a w ih =>
    have h1 : 1 ≤ (expand I node [a]).length := by
      by_cases ha : a = node
      · subst a
        rw [expand_singleton_node]
        cases I with
        | nil => exact False.elim (hI rfl)
        | cons b tail => simp
      · rw [expand_eq_of_node_notMem I (by simpa [eq_comm] using ha)]
        simp
    calc
      (a :: w).length = 1 + w.length := by simp [Nat.add_comm]
      _ ≤ (expand I node [a]).length + (expand I node w).length := Nat.add_le_add h1 ih
      _ = (expand I node (a :: w)).length := by
        rw [show a :: w = [a] ++ w from rfl, expand_append, List.length_append]

theorem expand_infix (I : List Nat) (node : Nat) {v w : List Nat} (hv : v <:+: w) :
    expand I node v <:+: expand I node w := by
  obtain ⟨l,r,hcat⟩ := hv
  refine ⟨expand I node l,expand I node r,?_⟩
  rw [← expand_append, ← expand_append, hcat]

theorem expand_length_lt (I : List Nat) (node : Nat) (hI : I ≠ [])
    {v w : List Nat} (hv : v <:+: w) (hlt : v.length < w.length) :
    (expand I node v).length < (expand I node w).length := by
  obtain ⟨l,r,rfl⟩ := hv
  have hl := expand_length_ge I node hI l
  have hr := expand_length_ge I node hI r
  rw [expand_append, expand_append]
  simp only [List.length_append] at hlt ⊢
  omega

end YMEYM.ActualVectorCutCollapsedWords
