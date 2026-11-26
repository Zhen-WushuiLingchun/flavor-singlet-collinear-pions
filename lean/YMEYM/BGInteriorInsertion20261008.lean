import YMEYM.BGInteriorVertexCut20261008

/-! Literal positive deconcatenations and a finite marked-block bijection.
The tuple enumerations below are the existing decomp2/3/4, with their exact
multiplicity; no cut factorization is a combinatorial premise. -/
noncomputable section
namespace YMEYM.BGInteriorInsertion20261008
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorChannels20261008
  BGInteriorExpansion20261008 BGInteriorVertexCut20261008

/-- Converse to the original binary partition specification. -/
theorem mem_decomp2_iff (A : List ℕ) (p : List ℕ × List ℕ) :
    p ∈ decomp2 A ↔ p.1 ≠ [] ∧ p.2 ≠ [] ∧ p.1 ++ p.2 = A := by
  constructor
  · exact decomp2_spec A p
  · rintro ⟨h₁,h₂,he⟩
    rcases p with ⟨P,Q⟩
    change P ≠ [] at h₁
    change Q ≠ [] at h₂
    change P ++ Q = A at he
    subst A
    induction P with
    | nil => exact False.elim (h₁ rfl)
    | cons a P ih =>
      cases P with
      | nil =>
        cases Q with
        | nil => exact False.elim (h₂ rfl)
        | cons b Q => simp [decomp2]
      | cons b P =>
        have hm := ih (by simp)
        cases Q with
        | nil => exact False.elim (h₂ rfl)
        | cons c Q =>
          change (a :: b :: P,c :: Q) ∈
            ([a],b :: P ++ c :: Q) ::
              (decomp2 (b :: P ++ c :: Q)).map (fun p => (a :: p.1,p.2))
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(b :: P,c :: Q),hm,rfl⟩)

theorem mem_decomp3_iff (A : List ℕ) (p : List ℕ × List ℕ × List ℕ) :
    p ∈ decomp3 A ↔ p.1 ≠ [] ∧ p.2.1 ≠ [] ∧ p.2.2 ≠ [] ∧
      p.1 ++ p.2.1 ++ p.2.2 = A := by
  constructor
  · exact decomp3_spec
  · rintro ⟨h₁,h₂,h₃,he⟩
    apply List.mem_flatMap.mpr
    refine ⟨(p.1,p.2.1 ++ p.2.2),?_,?_⟩
    · exact (mem_decomp2_iff _ _).mpr ⟨h₁,by simp [h₂],by simpa [List.append_assoc] using he⟩
    · exact List.mem_map.mpr ⟨(p.2.1,p.2.2),
        (mem_decomp2_iff _ _).mpr ⟨h₂,h₃,rfl⟩,rfl⟩

theorem mem_decomp4_iff (A : List ℕ) (p : List ℕ × List ℕ × List ℕ × List ℕ) :
    p ∈ decomp4 A ↔ p.1 ≠ [] ∧ p.2.1 ≠ [] ∧ p.2.2.1 ≠ [] ∧ p.2.2.2 ≠ [] ∧
      p.1 ++ p.2.1 ++ p.2.2.1 ++ p.2.2.2 = A := by
  constructor
  · exact decomp4_spec
  · rintro ⟨h₁,h₂,h₃,h₄,he⟩
    apply List.mem_flatMap.mpr
    refine ⟨(p.1,p.2.1 ++ p.2.2.1 ++ p.2.2.2),?_,?_⟩
    · exact (mem_decomp2_iff _ _).mpr ⟨h₁,by simp [h₂],by simpa [List.append_assoc] using he⟩
    · exact List.mem_map.mpr ⟨(p.2.1,p.2.2.1,p.2.2.2),
        (mem_decomp3_iff _ _).mpr ⟨h₂,h₃,h₄,rfl⟩,rfl⟩

/-- No literal binary partition occurs twice, even for a repeated-letter word. -/
theorem decomp2_nodup (A : List ℕ) : (decomp2 A).Nodup := by
  induction A using decomp2.induct with
  | case1 => simp [decomp2]
  | case2 a => simp [decomp2]
  | case3 a b t ih =>
    rw [decomp2,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨p,hp,he⟩ := List.mem_map.mp h
      have hne := (decomp2_spec _ _ hp).1
      have hp1 : a :: p.1 = [a] := congrArg Prod.fst he
      exact hne (List.cons.inj hp1).2
    · exact ih.map (by
        intro x y he
        apply Prod.ext
        · exact (List.cons.inj (congrArg Prod.fst he)).2
        · simpa only using congrArg (fun z : List ℕ × List ℕ => z.2) he)

theorem decomp3_nodup (A : List ℕ) : (decomp3 A).Nodup := by
  unfold decomp3
  apply List.nodup_flatMap.mpr
  constructor
  · intro p hp
    exact (decomp2_nodup p.2).map (by
      intro x y he
      apply Prod.ext
      · exact congrArg (fun z => z.2.1) he
      · exact congrArg (fun z => z.2.2) he)
  · apply (decomp2_nodup A).imp_of_mem
    intro p q hp hq hne
    apply List.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨x,hx,hex⟩ := List.mem_map.mp hv
    obtain ⟨y,hy,hey⟩ := List.mem_map.mp hv'
    have hhead : p.1 = q.1 := (congrArg Prod.fst hex).trans (congrArg Prod.fst hey).symm
    have he : p.1 ++ p.2 = q.1 ++ q.2 :=
      (decomp2_spec A p hp).2.2.trans (decomp2_spec A q hq).2.2.symm
    rw [← hhead] at he
    have htail : p.2 = q.2 := List.append_cancel_left he
    exact hne (Prod.ext hhead htail)

theorem decomp4_nodup (A : List ℕ) : (decomp4 A).Nodup := by
  unfold decomp4
  apply List.nodup_flatMap.mpr
  constructor
  · intro p hp
    exact (decomp3_nodup p.2).map (by
      intro x y he
      apply Prod.ext
      · exact congrArg (fun z => z.2.1) he
      · apply Prod.ext
        · exact congrArg (fun z => z.2.2.1) he
        · exact congrArg (fun z => z.2.2.2) he)
  · apply (decomp2_nodup A).imp_of_mem
    intro p q hp hq hne
    apply List.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨x,hx,hex⟩ := List.mem_map.mp hv
    obtain ⟨y,hy,hey⟩ := List.mem_map.mp hv'
    have hhead : p.1 = q.1 := (congrArg Prod.fst hex).trans (congrArg Prod.fst hey).symm
    have he : p.1 ++ p.2 = q.1 ++ q.2 :=
      (decomp2_spec A p hp).2.2.trans (decomp2_spec A q hq).2.2.symm
    rw [← hhead] at he
    have htail : p.2 = q.2 := List.append_cancel_left he
    exact hne (Prod.ext hhead htail)

/-- Contract a marked block by retaining its first letter as the fresh node.
On the relevant disjoint/context children this is inverse to literal expansion. -/
def contractCut (I : List ℕ) (q : ℕ) (A : List ℕ) : List ℕ :=
  A.filterMap (fun a => if a = I.headD 0 then some q else if a ∈ I then none else some a)

theorem contractCut_append (I : List ℕ) (q : ℕ) (A B : List ℕ) :
    contractCut I q (A ++ B) = contractCut I q A ++ contractCut I q B := by
  simp only [contractCut,List.filterMap_append]

theorem contractCut_marked (I : List ℕ) (q : ℕ) (hI : I ≠ []) (hn : I.Nodup) :
    contractCut I q I = [q] := by
  cases I with
  | nil => exact False.elim (hI rfl)
  | cons a I =>
    have ha : a ∉ I := (List.nodup_cons.mp hn).1
    have ht : contractCut (a :: I) q I = [] := by
      change I.filterMap _ = []
      apply List.filterMap_eq_nil_iff.mpr
      intro b hb
      have hbne : b ≠ a := by intro he; exact ha (he ▸ hb)
      simp only [List.headD_cons,ite_eq_right hbne,
        ite_eq_left (List.mem_cons_of_mem a hb)]
    simpa only [contractCut,List.filterMap_cons,List.headD_cons,ite_true] using
      congrArg (q :: ·) ht

theorem contractCut_external (I A : List ℕ) (q : ℕ) (hI : I ≠ [])
    (hd : A.Disjoint I) : contractCut I q A = A := by
  have hh : I.headD 0 ∈ I := by cases I <;> simp_all
  induction A with
  | nil => simp [contractCut]
  | cons a A ih =>
    have hn : a ∉ I := fun h => List.disjoint_left.mp hd (by simp) h
    have hne : a ≠ I.headD 0 := by intro he; exact hn (he ▸ hh)
    have ht : A.Disjoint I := List.disjoint_left.mpr (fun b hb hi =>
      List.disjoint_left.mp hd (by simp [hb]) hi)
    simpa only [contractCut,List.filterMap_cons,ite_eq_right hne,
      ite_eq_right hn] using congrArg (a :: ·) (ih ht)

theorem contractCut_flatten (I : List ℕ) (q : ℕ) (P : List (List ℕ)) :
    (P.map (contractCut I q)).flatten = contractCut I q P.flatten := by
  induction P with
  | nil => rfl
  | cons B P ih => simp only [List.map_cons,List.flatten_cons,contractCut_append,ih]

theorem inflateCut_flatten (I : List ℕ) (q : ℕ) (P : List (List ℕ)) :
    (P.map (inflateCut I q)).flatten = inflateCut I q P.flatten := by
  induction P with
  | nil => rfl
  | cons B P ih => simp only [List.map_cons,List.flatten_cons,inflateCut_append,ih]

/-- The contracted context has only the node or letters outside the marked set. -/
theorem contracted_letter (X I Z : List ℕ) (q a : ℕ)
    (hn : (X ++ I ++ Z).Nodup) (ha : a ∈ X ++ [q] ++ Z) :
    a = q ∨ a ∉ I := by
  simp only [List.mem_append,List.mem_singleton] at ha
  rcases ha with (ha | rfl) | ha
  · right
    intro hi
    exact (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2 a ha a hi rfl
  · exact Or.inl rfl
  · right
    intro hi
    exact (List.nodup_append.mp hn).2.2 a
      (List.mem_append.mpr (Or.inr hi)) a ha rfl

theorem contract_inflate (I A : List ℕ) (q : ℕ) (hI : I ≠ [])
    (hn : I.Nodup) (hletters : ∀ a ∈ A, a = q ∨ a ∉ I) :
    contractCut I q (inflateCut I q A) = A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have ht := ih (fun b hb => hletters b (by simp [hb]))
    rcases hletters a (by simp) with he | hnI
    · subst a
      simpa only [inflateCut,List.flatMap_cons,ite_true,contractCut_append,
        contractCut_marked I q hI hn,List.singleton_append] using congrArg ([q] ++ ·) ht
    · by_cases he : a = q
      · subst a
        simpa only [inflateCut,List.flatMap_cons,ite_true,contractCut_append,
          contractCut_marked I q hI hn,List.singleton_append] using congrArg ([q] ++ ·) ht
      · have hd : [a].Disjoint I := List.disjoint_left.mpr (by
          intro b hb hbI
          have hba : b = a := List.mem_singleton.mp hb
          exact hnI (hba ▸ hbI))
        change contractCut I q ((if a = q then I else [a]) ++ inflateCut I q A) = a :: A
        rw [ite_eq_right he,contractCut_append,contractCut_external I [a] q hI hd,ht]
        rfl

def ValidParts (n : ℕ) (A : List ℕ) (P : List (List ℕ)) : Prop :=
  P.length = n ∧ (∀ B ∈ P, B ≠ []) ∧ P.flatten = A

def HasBlock (I : List ℕ) (P : List (List ℕ)) : Prop :=
  ∃ B ∈ P, I.Sublist B

theorem child_sublist_of_flatten {A B : List ℕ} {P : List (List ℕ)}
    (hf : P.flatten = A) (hB : B ∈ P) : B.Sublist A := by
  rw [← hf]
  exact (List.infix_of_mem_flatten hB).sublist

/-- A full marked child forces every other child to avoid every marked letter. -/
theorem selected_child_shape (X I Z : List ℕ) (P : List (List ℕ))
    (hn : (X ++ I ++ Z).Nodup) (hf : P.flatten = X ++ I ++ Z)
    (hsel : HasBlock I P) (B : List ℕ) (hB : B ∈ P) :
    (∃ R S, R.Sublist X ∧ S.Sublist Z ∧ B = R ++ I ++ S) ∨ B.Disjoint I := by
  rcases hsel with ⟨C,hC,hIC⟩
  by_cases he : B = C
  · subst B
    exact Or.inl (cut_sublist_context_shape X I Z C hn
      (child_sublist_of_flatten hf hC) hIC)
  · right
    have hp : P.Pairwise List.Disjoint := (List.nodup_flatten.mp (hf ▸ hn)).2
    have hd : B.Disjoint C := hp.forall hB hC he
    exact List.disjoint_left.mpr (fun a hb hi => List.disjoint_left.mp hd hb (hIC.mem hi))

theorem context_disjoint_marked (X I Z : List ℕ) (hn : (X ++ I ++ Z).Nodup) :
    X.Disjoint I ∧ Z.Disjoint I := by
  refine ⟨List.disjoint_left.mpr ?_,List.disjoint_left.mpr ?_⟩
  · intro a ha hi
    exact (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2 a ha a hi rfl
  · intro a ha hi
    exact (List.nodup_append.mp hn).2.2 a (List.mem_append.mpr (Or.inr hi)) a ha rfl

theorem contractCut_context (X I Z : List ℕ) (q : ℕ)
    (hn : (X ++ I ++ Z).Nodup) (hI : I ≠ []) :
    contractCut I q (X ++ I ++ Z) = X ++ [q] ++ Z := by
  have hd := context_disjoint_marked X I Z hn
  have hIn : I.Nodup := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
  rw [contractCut_append,contractCut_append,contractCut_external I X q hI hd.1,
    contractCut_external I Z q hI hd.2,contractCut_marked I q hI hIn]

theorem selected_contract_child (X I Z : List ℕ) (q : ℕ) (P : List (List ℕ))
    (hn : (X ++ I ++ Z).Nodup) (hI : I ≠ []) (hq : q ∉ X ++ I ++ Z)
    (hf : P.flatten = X ++ I ++ Z) (hsel : HasBlock I P)
    (B : List ℕ) (hB : B ∈ P) :
    inflateCut I q (contractCut I q B) = B ∧
      (B ≠ [] → contractCut I q B ≠ []) := by
  have hd := context_disjoint_marked X I Z hn
  have hIn : I.Nodup := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
  rcases selected_child_shape X I Z P hn hf hsel B hB with ⟨R,S,hR,hS,rfl⟩ | hb
  · have hdR : R.Disjoint I := List.disjoint_left.mpr (fun a ha hi =>
      List.disjoint_left.mp hd.1 (hR.mem ha) hi)
    have hdS : S.Disjoint I := List.disjoint_left.mpr (fun a ha hi =>
      List.disjoint_left.mp hd.2 (hS.mem ha) hi)
    have hqR : q ∉ R := fun h => hq (by simp [hR.mem h])
    have hqS : q ∉ S := fun h => hq (by simp [hS.mem h])
    rw [contractCut_append,contractCut_append,contractCut_external I R q hI hdR,
      contractCut_external I S q hI hdS,contractCut_marked I q hI hIn]
    exact ⟨inflateCut_context R I S q hqR hqS,by simp⟩
  · rw [contractCut_external I B q hI hb]
    have hqB : q ∉ B := fun h => hq ((child_sublist_of_flatten hf hB).mem h)
    exact ⟨inflateCut_external I q B hqB,id⟩

theorem selected_contract_valid (n : ℕ) (X I Z : List ℕ) (q : ℕ)
    (hn : (X ++ I ++ Z).Nodup) (hI : I ≠ []) (hq : q ∉ X ++ I ++ Z)
    (P : List (List ℕ)) (hv : ValidParts n (X ++ I ++ Z) P) (hs : HasBlock I P) :
    ValidParts n (X ++ [q] ++ Z) (P.map (contractCut I q)) ∧
      (P.map (contractCut I q)).map (inflateCut I q) = P := by
  constructor
  · refine ⟨by simpa only [List.length_map] using hv.1,?_,?_⟩
    · intro C hC
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hC
      exact (selected_contract_child X I Z q P hn hI hq hv.2.2 hs B hB).2 (hv.2.1 B hB)
    · rw [contractCut_flatten,hv.2.2,contractCut_context X I Z q hn hI]
  · rw [List.map_map]
    have he : P.map (inflateCut I q ∘ contractCut I q) = P.map id := by
      apply List.map_congr_left
      intro B hB
      exact (selected_contract_child X I Z q P hn hI hq hv.2.2 hs B hB).1
    simpa only [List.map_id] using he

theorem contracted_inflate_valid (n : ℕ) (X I Z : List ℕ) (q : ℕ)
    (hn : (X ++ I ++ Z).Nodup) (hI : I ≠ []) (hq : q ∉ X ++ I ++ Z)
    (P : List (List ℕ)) (hv : ValidParts n (X ++ [q] ++ Z) P) :
    (ValidParts n (X ++ I ++ Z) (P.map (inflateCut I q)) ∧
      HasBlock I (P.map (inflateCut I q))) ∧
      (P.map (inflateCut I q)).map (contractCut I q) = P := by
  have hIn : I.Nodup := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
  have hi : ∀ B ∈ P, contractCut I q (inflateCut I q B) = B := by
    intro B hB
    apply contract_inflate I B q hI hIn
    intro a ha
    exact contracted_letter X I Z q a hn ((child_sublist_of_flatten hv.2.2 hB).mem ha)
  have hqX : q ∉ X := fun h => hq (by simp [h])
  have hqZ : q ∉ Z := fun h => hq (by simp [h])
  constructor
  · constructor
    · refine ⟨by simpa only [List.length_map] using hv.1,?_,?_⟩
      · intro C hC hnil
        obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hC
        apply hv.2.1 B hB
        simpa only [hnil,contractCut,List.filterMap_nil] using (hi B hB).symm
      · rw [inflateCut_flatten,hv.2.2,inflateCut_context X I Z q hqX hqZ]
    · have hmem : q ∈ P.flatten := by rw [hv.2.2]; simp
      obtain ⟨B,hB,hqB⟩ := List.mem_flatten.mp hmem
      obtain ⟨L,R,he,_⟩ := List.eq_append_cons_of_mem hqB
      refine ⟨inflateCut I q B,List.mem_map.mpr ⟨B,hB,rfl⟩,?_⟩
      rw [he,inflateCut_append]
      have heq : inflateCut I q (q :: R) = I ++ inflateCut I q R := by
        simp only [inflateCut,List.flatMap_cons,ite_true]
      rw [heq]
      exact (List.sublist_append_left I (inflateCut I q R)).trans
        (List.sublist_append_right (inflateCut I q L) _)
  · rw [List.map_map]
    have he : P.map (contractCut I q ∘ inflateCut I q) = P.map id := by
      apply List.map_congr_left
      intro B hB
      exact hi B hB
    simpa only [List.map_id] using he

/-- Exact finite marked-partition bijection, expressed as a permutation of
literal lists. The exported arity dictionaries instantiate both enumeration
specifications and both no-duplicate facts from their actual definitions. -/
theorem marked_partition_perm (n : ℕ) (X I Z : List ℕ) (q : ℕ)
    (hn : (X ++ I ++ Z).Nodup) (hI : I ≠ []) (hq : q ∉ X ++ I ++ Z)
    (original contracted : List (List (List ℕ)))
    (horiginal : ∀ P, P ∈ original ↔ ValidParts n (X ++ I ++ Z) P)
    (hcontracted : ∀ P, P ∈ contracted ↔ ValidParts n (X ++ [q] ++ Z) P)
    (hno : original.Nodup) (hnc : contracted.Nodup) :
    (original.filter (fun P => decide (HasBlock I P))).Perm
      (contracted.map (List.map (inflateCut I q))) := by
  classical
  apply (List.perm_ext_iff_of_nodup (hno.filter _) (List.Nodup.map_on ?_ hnc)).mpr
  · intro P
    simp only [List.mem_filter,List.mem_map,decide_eq_true_eq]
    constructor
    · rintro ⟨hP,hs⟩
      have hi := selected_contract_valid n X I Z q hn hI hq P ((horiginal P).mp hP) hs
      exact ⟨P.map (contractCut I q),(hcontracted _).mpr hi.1,hi.2⟩
    · rintro ⟨Q,hQ,rfl⟩
      have hi := contracted_inflate_valid n X I Z q hn hI hq Q ((hcontracted Q).mp hQ)
      exact ⟨(horiginal _).mpr hi.1.1,hi.1.2⟩
  · intro P hP Q hQ he
    have hp := (contracted_inflate_valid n X I Z q hn hI hq P ((hcontracted P).mp hP)).2
    have hq' := (contracted_inflate_valid n X I Z q hn hI hq Q ((hcontracted Q).mp hQ)).2
    exact hp.symm.trans ((congrArg (List.map (contractCut I q)) he).trans hq')

theorem selectedSum_filter {α M : Type*} [AddCommMonoid M]
    (P : α → Prop) (l : List α) (f : α → M) :
    selectedSum P l f = ((l.filter (fun a => decide (P a))).map f).sum := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a
    · simpa [selectedSum,h] using congrArg (f a + ·) ih
    · simpa [selectedSum,h] using ih


def pack2 (a : List ℕ × List ℕ) : List (List ℕ) := [a.1,a.2]
def unpack2 (P : List (List ℕ)) : List ℕ × List ℕ := (P.headD [],P.tail.headD [])
def parts2 (A : List ℕ) : List (List (List ℕ)) := (decomp2 A).map pack2

theorem parts2_nodup (A : List ℕ) : (parts2 A).Nodup :=
  (decomp2_nodup A).map ((show Function.LeftInverse unpack2 pack2 from fun _ => rfl).injective)

theorem mem_parts2_iff (A : List ℕ) (P : List (List ℕ)) :
    P ∈ parts2 A ↔ ValidParts 2 A P := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have hs := (mem_decomp2_iff A a).mp ha
    refine ⟨rfl,?_,?_⟩
    · intro B hB
      simp [pack2] at hB
      rcases hB with rfl | rfl
      · exact hs.1
      · exact hs.2.1
    · simpa only [pack2,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hs.2.2
  · intro hv
    rcases P with _ | ⟨B0,P⟩
    · simp [ValidParts] at hv
    rcases P with _ | ⟨B1,P⟩
    · simp [ValidParts] at hv
    have hlen : P.length = 0 := by have h := hv.1; simp only [List.length_cons] at h; omega
    have hnil : P = [] := List.length_eq_zero_iff.mp hlen
    subst P
    apply List.mem_map.mpr
    refine ⟨(B0,B1),?_,rfl⟩
    apply (mem_decomp2_iff A _).mpr
    refine ⟨hv.2.1 B0 (by simp),hv.2.1 B1 (by simp),?_⟩
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hv.2.2

def pack3 (a : List ℕ × List ℕ × List ℕ) : List (List ℕ) := [a.1,a.2.1,a.2.2]
def unpack3 (P : List (List ℕ)) : List ℕ × List ℕ × List ℕ := (P.headD [],P.tail.headD [],P.tail.tail.headD [])
def parts3 (A : List ℕ) : List (List (List ℕ)) := (decomp3 A).map pack3

theorem parts3_nodup (A : List ℕ) : (parts3 A).Nodup :=
  (decomp3_nodup A).map ((show Function.LeftInverse unpack3 pack3 from fun _ => rfl).injective)

theorem mem_parts3_iff (A : List ℕ) (P : List (List ℕ)) :
    P ∈ parts3 A ↔ ValidParts 3 A P := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have hs := (mem_decomp3_iff A a).mp ha
    refine ⟨rfl,?_,?_⟩
    · intro B hB
      simp [pack3] at hB
      rcases hB with rfl | rfl | rfl
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2.1
    · simpa only [pack3,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hs.2.2.2
  · intro hv
    rcases P with _ | ⟨B0,P⟩
    · simp [ValidParts] at hv
    rcases P with _ | ⟨B1,P⟩
    · simp [ValidParts] at hv
    rcases P with _ | ⟨B2,P⟩
    · simp [ValidParts] at hv
    have hlen : P.length = 0 := by have h := hv.1; simp only [List.length_cons] at h; omega
    have hnil : P = [] := List.length_eq_zero_iff.mp hlen
    subst P
    apply List.mem_map.mpr
    refine ⟨(B0,B1,B2),?_,rfl⟩
    apply (mem_decomp3_iff A _).mpr
    refine ⟨hv.2.1 B0 (by simp),hv.2.1 B1 (by simp),hv.2.1 B2 (by simp),?_⟩
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hv.2.2

def pack4 (a : List ℕ × List ℕ × List ℕ × List ℕ) : List (List ℕ) := [a.1,a.2.1,a.2.2.1,a.2.2.2]
def unpack4 (P : List (List ℕ)) : List ℕ × List ℕ × List ℕ × List ℕ := (P.headD [],P.tail.headD [],P.tail.tail.headD [],P.tail.tail.tail.headD [])
def parts4 (A : List ℕ) : List (List (List ℕ)) := (decomp4 A).map pack4

theorem parts4_nodup (A : List ℕ) : (parts4 A).Nodup :=
  (decomp4_nodup A).map ((show Function.LeftInverse unpack4 pack4 from fun _ => rfl).injective)

theorem mem_parts4_iff (A : List ℕ) (P : List (List ℕ)) :
    P ∈ parts4 A ↔ ValidParts 4 A P := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    have hs := (mem_decomp4_iff A a).mp ha
    refine ⟨rfl,?_,?_⟩
    · intro B hB
      simp [pack4] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2.1
      · exact hs.2.2.2.1
    · simpa only [pack4,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hs.2.2.2.2
  · intro hv
    rcases P with _ | ⟨B0,P⟩
    · simp [ValidParts] at hv
    rcases P with _ | ⟨B1,P⟩
    · simp [ValidParts] at hv
    rcases P with _ | ⟨B2,P⟩
    · simp [ValidParts] at hv
    rcases P with _ | ⟨B3,P⟩
    · simp [ValidParts] at hv
    have hlen : P.length = 0 := by have h := hv.1; simp only [List.length_cons] at h; omega
    have hnil : P = [] := List.length_eq_zero_iff.mp hlen
    subst P
    apply List.mem_map.mpr
    refine ⟨(B0,B1,B2,B3),?_,rfl⟩
    apply (mem_decomp4_iff A _).mpr
    refine ⟨hv.2.1 B0 (by simp),hv.2.1 B1 (by simp),hv.2.1 B2 (by simp),hv.2.1 B3 (by simp),?_⟩
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using hv.2.2


theorem selectedSum_map {α β M : Type*} [AddCommMonoid M]
    (P : β → Prop) (l : List α) (g : α → β) (f : β → M) :
    selectedSum P (l.map g) f = selectedSum (P ∘ g) l (f ∘ g) := by
  simp only [selectedSum,List.map_map,Function.comp_def]

def inflate2 (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (inflateCut I q a.1,inflateCut I q a.2)

theorem unpack2_pack2 (a : List ℕ × List ℕ) : unpack2 (pack2 a) = a := rfl

theorem unpack2_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ) :
    unpack2 ((pack2 a).map (inflateCut I q)) = inflate2 I q a := rfl

theorem hasBlock_pack2 (I : List ℕ) (a : List ℕ × List ℕ) :
    HasBlock I (pack2 a) ↔ hasCut2 I a := by
  simp [HasBlock,pack2,hasCut2]

/-- Complete literal arity-2 marked insertion dictionary, with all exterior
contexts including endpoints. No target BG identity is an input. -/
theorem sum_decomp2_marked_insertion {M : Type*} [AddCommMonoid M]
    (X I Z : List ℕ) (q : ℕ) (hn : (X ++ I ++ Z).Nodup)
    (hI : I ≠ []) (hq : q ∉ X ++ I ++ Z) (f : List ℕ × List ℕ → M) :
    selectedSum (hasCut2 I) (decomp2 (X ++ I ++ Z)) f =
      ((decomp2 (X ++ [q] ++ Z)).map (fun a => f (inflate2 I q a))).sum := by
  have hp := marked_partition_perm 2 X I Z q hn hI hq
    (parts2 (X ++ I ++ Z)) (parts2 (X ++ [q] ++ Z))
    (mem_parts2_iff _) (mem_parts2_iff _) (parts2_nodup _) (parts2_nodup _)
  have he := (hp.map (fun P => f (unpack2 P))).sum_eq
  rw [← selectedSum_filter] at he
  simpa only [parts2,selectedSum_map,Function.comp_def,hasBlock_pack2,
    unpack2_pack2,List.map_map,unpack2_inflate] using he

def inflate3 (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ × List ℕ :=
  (inflateCut I q a.1,inflateCut I q a.2.1,inflateCut I q a.2.2)

theorem unpack3_pack3 (a : List ℕ × List ℕ × List ℕ) : unpack3 (pack3 a) = a := rfl

theorem unpack3_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ) :
    unpack3 ((pack3 a).map (inflateCut I q)) = inflate3 I q a := rfl

theorem hasBlock_pack3 (I : List ℕ) (a : List ℕ × List ℕ × List ℕ) :
    HasBlock I (pack3 a) ↔ hasCut3 I a := by
  simp [HasBlock,pack3,hasCut3]

/-- Complete literal arity-3 marked insertion dictionary, with all exterior
contexts including endpoints. No target BG identity is an input. -/
theorem sum_decomp3_marked_insertion {M : Type*} [AddCommMonoid M]
    (X I Z : List ℕ) (q : ℕ) (hn : (X ++ I ++ Z).Nodup)
    (hI : I ≠ []) (hq : q ∉ X ++ I ++ Z) (f : List ℕ × List ℕ × List ℕ → M) :
    selectedSum (hasCut3 I) (decomp3 (X ++ I ++ Z)) f =
      ((decomp3 (X ++ [q] ++ Z)).map (fun a => f (inflate3 I q a))).sum := by
  have hp := marked_partition_perm 3 X I Z q hn hI hq
    (parts3 (X ++ I ++ Z)) (parts3 (X ++ [q] ++ Z))
    (mem_parts3_iff _) (mem_parts3_iff _) (parts3_nodup _) (parts3_nodup _)
  have he := (hp.map (fun P => f (unpack3 P))).sum_eq
  rw [← selectedSum_filter] at he
  simpa only [parts3,selectedSum_map,Function.comp_def,hasBlock_pack3,
    unpack3_pack3,List.map_map,unpack3_inflate] using he

def inflate4 (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ × List ℕ × List ℕ :=
  (inflateCut I q a.1,inflateCut I q a.2.1,inflateCut I q a.2.2.1,inflateCut I q a.2.2.2)

theorem unpack4_pack4 (a : List ℕ × List ℕ × List ℕ × List ℕ) : unpack4 (pack4 a) = a := rfl

theorem unpack4_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ × List ℕ) :
    unpack4 ((pack4 a).map (inflateCut I q)) = inflate4 I q a := rfl

theorem hasBlock_pack4 (I : List ℕ) (a : List ℕ × List ℕ × List ℕ × List ℕ) :
    HasBlock I (pack4 a) ↔ hasCut4 I a := by
  simp [HasBlock,pack4,hasCut4]

/-- Complete literal arity-4 marked insertion dictionary, with all exterior
contexts including endpoints. No target BG identity is an input. -/
theorem sum_decomp4_marked_insertion {M : Type*} [AddCommMonoid M]
    (X I Z : List ℕ) (q : ℕ) (hn : (X ++ I ++ Z).Nodup)
    (hI : I ≠ []) (hq : q ∉ X ++ I ++ Z) (f : List ℕ × List ℕ × List ℕ × List ℕ → M) :
    selectedSum (hasCut4 I) (decomp4 (X ++ I ++ Z)) f =
      ((decomp4 (X ++ [q] ++ Z)).map (fun a => f (inflate4 I q a))).sum := by
  have hp := marked_partition_perm 4 X I Z q hn hI hq
    (parts4 (X ++ I ++ Z)) (parts4 (X ++ [q] ++ Z))
    (mem_parts4_iff _) (mem_parts4_iff _) (parts4_nodup _) (parts4_nodup _)
  have he := (hp.map (fun P => f (unpack4 P))).sum_eq
  rw [← selectedSum_filter] at he
  simpa only [parts4,selectedSum_map,Function.comp_def,hasBlock_pack4,
    unpack4_pack4,List.map_map,unpack4_inflate] using he


theorem pack2_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ) :
    pack2 (inflate2 I q a) = (pack2 a).map (inflateCut I q) := rfl

theorem pack3_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ) :
    pack3 (inflate3 I q a) = (pack3 a).map (inflateCut I q) := rfl

theorem pack4_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ × List ℕ) :
    pack4 (inflate4 I q a) = (pack4 a).map (inflateCut I q) := rfl


/-- Two literal insertion dictionaries compose without changing any ordered
partition occurrence or vertex coefficient. -/
theorem two_sided_decomp2_marked_insertion {M : Type*} [AddCommMonoid M]
    (X I Z U J V : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI : I ≠ []) (hJ : J ≠ [])
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V)
    (f : (List ℕ × List ℕ) → (List ℕ × List ℕ) → M) :
    selectedSum (hasCut2 I) (decomp2 (X ++ I ++ Z)) (fun a =>
      selectedSum (hasCut2 J) (decomp2 (U ++ J ++ V)) (f a)) =
      ((decomp2 (X ++ [q] ++ Z)).map (fun a =>
        ((decomp2 (U ++ [q] ++ V)).map (fun b => f (inflate2 I q a) (inflate2 J q b))).sum)).sum := by
  rw [sum_decomp2_marked_insertion X I Z q hA hI hqA]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact sum_decomp2_marked_insertion U J V q hB hJ hqB (f (inflate2 I q a))

/-- Two literal insertion dictionaries compose without changing any ordered
partition occurrence or vertex coefficient. -/
theorem two_sided_decomp3_marked_insertion {M : Type*} [AddCommMonoid M]
    (X I Z U J V : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI : I ≠ []) (hJ : J ≠ [])
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V)
    (f : (List ℕ × List ℕ × List ℕ) → (List ℕ × List ℕ × List ℕ) → M) :
    selectedSum (hasCut3 I) (decomp3 (X ++ I ++ Z)) (fun a =>
      selectedSum (hasCut3 J) (decomp3 (U ++ J ++ V)) (f a)) =
      ((decomp3 (X ++ [q] ++ Z)).map (fun a =>
        ((decomp3 (U ++ [q] ++ V)).map (fun b => f (inflate3 I q a) (inflate3 J q b))).sum)).sum := by
  rw [sum_decomp3_marked_insertion X I Z q hA hI hqA]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact sum_decomp3_marked_insertion U J V q hB hJ hqB (f (inflate3 I q a))

/-- Two literal insertion dictionaries compose without changing any ordered
partition occurrence or vertex coefficient. -/
theorem two_sided_decomp4_marked_insertion {M : Type*} [AddCommMonoid M]
    (X I Z U J V : List ℕ) (q : ℕ)
    (hA : (X ++ I ++ Z).Nodup) (hB : (U ++ J ++ V).Nodup)
    (hI : I ≠ []) (hJ : J ≠ [])
    (hqA : q ∉ X ++ I ++ Z) (hqB : q ∉ U ++ J ++ V)
    (f : (List ℕ × List ℕ × List ℕ × List ℕ) → (List ℕ × List ℕ × List ℕ × List ℕ) → M) :
    selectedSum (hasCut4 I) (decomp4 (X ++ I ++ Z)) (fun a =>
      selectedSum (hasCut4 J) (decomp4 (U ++ J ++ V)) (f a)) =
      ((decomp4 (X ++ [q] ++ Z)).map (fun a =>
        ((decomp4 (U ++ [q] ++ V)).map (fun b => f (inflate4 I q a) (inflate4 J q b))).sum)).sum := by
  rw [sum_decomp4_marked_insertion X I Z q hA hI hqA]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact sum_decomp4_marked_insertion U J V q hB hJ hqB (f (inflate4 I q a))

end YMEYM.BGInteriorInsertion20261008
