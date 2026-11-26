import YMEYM.CayleyPermutationLimit

/-! Natural disk labels, with every actual Cvec column on one fixed path. -/
set_option autoImplicit false
namespace YMEYM.DiskPionCommonPath
noncomputable section
open CayleyTrees CayleyGramWords CayleyConservingPath

def label (L a : ℕ) : Label (Fin L) :=
  if h : 2 ≤ a ∧ a < L+2 then Label.hard ⟨a-2,by omega⟩ else Label.soft

theorem label_one (L : ℕ) : label L 1 = Label.soft := by simp [label]

theorem label_hard (L : ℕ) (a : ℕ) (h : 2 ≤ a ∧ a < L+2) :
    label L a = Label.hard ⟨a-2,by omega⟩ := by simp [label,h]

theorem hardLabels_perm (L : ℕ) :
    ((DiskKernelRows.hardLabels (L+3)).map (label L)).Perm (hardWord : List (Label (Fin L))) := by
  have hm (a : ℕ) : a ∈ DiskKernelRows.hardLabels (L+3) ↔ 2 ≤ a ∧ a < L+2 := by
    simp only [DiskKernelRows.hardLabels,Nat.add_sub_cancel,List.mem_range']
    constructor
    · rintro ⟨k,hk,rfl⟩; omega
    · intro ha; exact ⟨a-2,by omega,by omega⟩
  have hn : ((DiskKernelRows.hardLabels (L+3)).map (label L)).Nodup := by
    apply List.Nodup.map_on ?_ (by simpa [DiskKernelRows.hardLabels] using (List.nodup_range' (s:=2) (n:=L)))
    intro a ha b hb hab
    rw [label_hard L a ((hm a).mp ha),label_hard L b ((hm b).mp hb)] at hab
    have hv := congrArg Fin.val (Label.hard.inj hab)
    have := (hm a).mp ha
    have := (hm b).mp hb
    dsimp at hv
    omega
  apply (List.perm_ext_iff_of_nodup hn
    ((Finset.nodup_toList (Finset.univ : Finset (Fin L))).map (by intro a b h; exact Label.hard.inj h))).mpr
  intro a
  cases a with
  | soft =>
    simp only [hardWord,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨b,hb,hb'⟩
      rw [label_hard L b ((hm b).mp hb)] at hb'
      cases hb'
    · rintro ⟨b,hb⟩; cases hb
  | half =>
    simp only [hardWord,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨b,hb,hb'⟩
      rw [label_hard L b ((hm b).mp hb)] at hb'
      cases hb'
    · rintro ⟨b,hb⟩; cases hb
  | hard k =>
    have hmem : Label.hard k ∈ (hardWord : List (Label (Fin L))) := by simp [hardWord]
    constructor
    · intro _; exact hmem
    intro _
    apply List.mem_map.mpr
    refine ⟨k.val+2,(hm _).mpr (by have := k.isLt; omega),?_⟩
    rw [label_hard L (k.val+2) (by have := k.isLt; omega)]
    congr 1

def path (L : ℕ) (a : ℕ) : Option (Fin L) → LaurentSeries ℚ := momentum (label L a)
def endpoint (L : ℕ) (a : ℕ) : Fin L → ℚ := leaf (label L a)

theorem Cvec_limit (L : ℕ) (hL : 3 ≤ L) (ho : L % 2 = 1)
    (i j : Fin L) (hij : i≠j) (r : List ℕ) (hr : r ∈ DiskKernelRows.columns (L+3)) :
    CayleySoftRegular.Specializes
      (DiskSource.Cvec (metric i j) (path L) parent (L+3) r)
      ((1/2 : ℚ) * numer (CayleyGramFamily.metric i j) (r.map (endpoint L))) := by
  have hp := ((List.mem_permutations'.mp hr).map (label L)).trans (hardLabels_perm L)
  have hh := CayleyPermutationLimit.column_limit i j hij (by simpa using hL)
    (by simpa using ho) (r.map (label L)) hp
  change CayleySoftRegular.Specializes
    (DiskSource.Cvec (metric i j) (momentum ∘ label L) parent (L+3) r)
    ((1/2 : ℚ) * numer (CayleyGramFamily.metric i j) (r.map (leaf ∘ label L)))
  simpa [DiskSource.Cvec,List.map_map,label_one,momentum] using hh

end
end YMEYM.DiskPionCommonPath
