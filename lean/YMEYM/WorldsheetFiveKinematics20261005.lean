import YMEYM.WorldsheetBGU120261005
import YMEYM.DiskIntegrandBCJ125

/-! A shared literal five-point Mandelstam table. The old125 regularity
interface includes noncontiguous sublists; its domain is stated explicitly. -/
namespace YMEYM.WorldsheetFiveKinematics20261005
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.DiskPeriodBG YMEYM.DiskAmputatedSine085 YMEYM.DiskLeadingInsertion
open YMEYM.WorldsheetFiveFubini20261005 YMEYM.WorldsheetFiveBCJ20261005
open YMEYM.WorldsheetBGU120261005 YMEYM.WorldsheetBCJPT20261005
open YMEYM.WorldsheetGaugeChain20261005

def upperFinite (q : Kinematics) : ℕ → ℕ → ℝ
  | 1,2 => q.s12
  | 1,3 => q.s13
  | 1,4 => s14 q
  | 2,3 => q.s23
  | 2,4 => q.s24
  | 3,4 => q.s34
  | _,_ => 0

def finitePair (q : Kinematics) (i j : ℕ) : ℝ :=
  if i ≤ j then upperFinite q i j else upperFinite q j i

/-- Leg5 is fixed by conservation; all source labels are literal Nat labels. -/
def sourceTable (q : Kinematics) (i j : ℕ) : ℂ :=
  if i=5 then
    if j=5 then 0 else -(([1,2,3,4].map (finitePair q j)).sum:ℝ)
  else if j=5 then -(([1,2,3,4].map (finitePair q i)).sum:ℝ)
  else (finitePair q i j:ℂ)

def GenericCone (q : Kinematics) : Prop :=
  OpenCone q ∧ q.s13≠0 ∧ q.s13+q.s23+q.s34≠0
def PositiveCone (q : Kinematics) : Prop := ∀ i : Fin 5, 0<q i

theorem finitePair_symmetric (q : Kinematics) (i j : ℕ) :
    finitePair q i j=finitePair q j i := by
  unfold finitePair
  by_cases h : i ≤ j
  · by_cases h' : j ≤ i
    · have e := Nat.le_antisymm h h'
      subst j
      rfl
    · simp [h,h']
  · have h' : j ≤ i := (le_total i j).resolve_left h
    simp [h,h']

theorem sourceTable_symmetric (q : Kinematics) (i j : ℕ) :
    sourceTable q i j=sourceTable q j i := by
  by_cases hi : i=5
  · subst i
    by_cases hj : j=5
    · subst j; rfl
    · simp [sourceTable,hj]
  · by_cases hj : j=5
    · subst j; simp [sourceTable,hi]
    · simp [sourceTable,hi,hj,finitePair_symmetric]

theorem sp_sourceTable (q : Kinematics) (i j : ℕ) :
    sp (sourceTable q) i j=sourceTable q i j := by
  unfold sp
  split
  · rfl
  · exact sourceTable_symmetric q j i

theorem sourceTable_massless (q : Kinematics) (i : Fin 5) :
    sourceTable q (i.val+1) (i.val+1)=0 := by
  fin_cases i <;> norm_num [sourceTable,finitePair,upperFinite]

theorem sourceTable_conservation (q : Kinematics) (i : Fin 5) :
    ([1,2,3,4,5].map (sourceTable q (i.val+1))).sum=0 := by
  fin_cases i
  all_goals norm_num [sourceTable,finitePair,upperFinite,s14,s123]
  all_goals ring

theorem source_root_zero (q : Kinematics) : sA (sourceTable q) [1,2,3,4]=0 := by
  norm_num [sA,sp_sourceTable,sourceTable,finitePair,upperFinite]
  simp only [s14,s123,Complex.ofReal_add,Complex.ofReal_neg]
  ring

theorem source_incident (q : Kinematics) (i : Fin 3) :
    sp (sourceTable q) 2 (hardLabel i)=incident q i := by
  fin_cases i <;>
    norm_num [sp_sourceTable,sourceTable,finitePair,upperFinite,hardLabel,sourceLabel,
      hardEmbed,incident]

theorem source_hardPair (q : Kinematics) (i j : Fin 3) :
    sp (sourceTable q) (hardLabel i) (hardLabel j)=hardPair q i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sp_sourceTable,sourceTable,finitePair,upperFinite,hardLabel,sourceLabel,
      hardEmbed,hardPair]

theorem source_prefix_kdot (q : Kinematics) (first : Fin 3)
    (p : List (Fin 3) × List (Fin 3)) :
    kdot (sp (sourceTable q)) [2] (hardLabel first::p.1.map hardLabel)=
      rowWeight q first p := by
  rw [YMEYM.DiskIntegrandBCJ125.kdot_sp_singleton]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,source_incident,
    rowWeight]

def properWords : List (List ℕ) :=
  [[1,2],[1,3],[1,4],[2,3],[2,4],[3,4],[1,2,3],[1,2,4],[1,3,4],[2,3,4]]
def properValues (q : Kinematics) : List ℝ :=
  [q.s12,q.s13,s14 q,q.s23,q.s24,q.s34,s123 q,-(q.s13+q.s23+q.s34),
    -(q.s12+q.s23+q.s24),q.s23+q.s24+q.s34]

theorem proper_word_enumeration (W : List ℕ) (hW : W.Sublist [1,2,3,4])
    (h2 : 2≤W.length) (h4 : W.length<4) : W ∈ properWords := by
  have hm := List.mem_sublists.mpr hW
  have hlist : ([1,2,3,4]:List ℕ).sublists=
    [[],[1],[2],[1,2],[3],[1,3],[2,3],[1,2,3],
      [4],[1,4],[2,4],[1,2,4],[3,4],[1,3,4],[2,3,4],[1,2,3,4]] := by decide
  rw [hlist] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp_all [properWords]

theorem proper_channel_values (q : Kinematics) :
    properWords.map (sA (sourceTable q))=(properValues q).map (fun x => (x:ℂ)) := by
  norm_num [properWords,properValues,sA,sp_sourceTable,sourceTable,finitePair,upperFinite,
    s14,s123]
  ring_nf
  trivial

theorem proper_values_ne_zero (q : Kinematics) (hq : GenericCone q)
    (r : ℝ) (hr : r ∈ properValues q) : r≠0 := by
  rcases hq with ⟨⟨h12,h23,h24,h34,h123⟩,h13,h134⟩
  simp only [properValues,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ne_of_gt h12
  · exact h13
  · exact neg_ne_zero.mpr (ne_of_gt (add_pos (add_pos h123 h24) h34))
  · exact ne_of_gt h23
  · exact ne_of_gt h24
  · exact ne_of_gt h34
  · exact ne_of_gt h123
  · exact neg_ne_zero.mpr h134
  · exact neg_ne_zero.mpr (ne_of_gt (add_pos (add_pos h12 h23) h24))
  · exact ne_of_gt (add_pos (add_pos h23 h24) h34)

theorem source_properRegular (q : Kinematics) (hq : GenericCone q) :
    ProperRegular (sourceTable q) [1,2,3,4] := by
  intro U hU hshort W hW htwo
  have hproper := proper_word_enumeration W (hW.trans hU) htwo
    (lt_of_le_of_lt hW.length_le hshort)
  have hmass : sA (sourceTable q) W ∈ (properValues q).map (fun r => (r:ℂ)) := by
    rw [← proper_channel_values]
    exact List.mem_map.mpr ⟨W,hproper,rfl⟩
  have hex : ∃ r : ℝ, r ∈ properValues q ∧ (r:ℂ)=sA (sourceTable q) W :=
    List.mem_map.mp hmass
  rcases hex with ⟨r,hr,heq⟩
  rw [← heq]
  exact Complex.ofReal_ne_zero.mpr (proper_values_ne_zero q hq r hr)

theorem positiveCone_generic (q : Kinematics) (hq : PositiveCone q) : GenericCone q := by
  have h12 : 0<q.s12 := hq 0
  have h13 : 0<q.s13 := hq 1
  have h23 : 0<q.s23 := hq 2
  have h24 : 0<q.s24 := hq 3
  have h34 : 0<q.s34 := hq 4
  exact ⟨⟨h12,h23,h24,h34,add_pos (add_pos h12 h13) h23⟩,
    ne_of_gt h13,ne_of_gt (add_pos (add_pos h13 h23) h34)⟩

theorem legacy_cuts_positional {ι : Type*} (W : List ι) :
    YMEYM.CayleyRowIdentity.cuts W=positionalCuts W := by
  induction W with
  | nil => rfl
  | cons b bs ih => simp [YMEYM.CayleyRowIdentity.cuts_cons,positionalCuts,ih]

theorem kdot_source_nil (q : Kinematics) : kdot (sp (sourceTable q)) [2] []=0 := by
  simp [kdot]

/-- All three nonzero-weight slots, with the exact old125 numerator. -/
theorem five_BG_correction_BCJ (q : Kinematics) (hq : GenericCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) :
    ((positionalCuts M).map (fun p => rowWeight q first p*
      (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2)).sum=0 := by
  have hh : (hardLabel first::M.map hardLabel).Perm [1,3,4] := by
    simpa [hardLabel,sourceLabel,hardEmbed] using hp.map hardLabel
  have hperm : (2::hardLabel first::M.map hardLabel).Perm [1,2,3,4] :=
    (hh.cons 2).trans (List.Perm.swap 1 2 [3,4])
  have h := YMEYM.DiskIntegrandBCJ125.literal_second_word_bcj (sourceTable q) 2
    [1,2,3,4] (hardLabel first::M.map hardLabel) (by decide) hperm
    (source_properRegular q hq) (source_root_zero q)
  rw [legacy_cuts_positional] at h
  simpa only [positionalCuts,positionalCuts_map,List.map_cons,List.sum_cons,List.map_map,
    Function.comp_def,List.nil_append,List.cons_append,List.append_assoc,List.singleton_append,
    kdot_source_nil,zero_mul,zero_add,source_prefix_kdot,source_afterWord] using h

theorem five_BG_correction_BCJ_phase (q : Kinematics) (hq : GenericCone q)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2])
    (zeta phase : ℂ) :
    ((positionalCuts M).map (fun p => rowWeight q first p*(phase*zeta*
      (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2))).sum=0 := by
  have he : ((positionalCuts M).map (fun p => rowWeight q first p*(phase*zeta*
      (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2))).sum=
      (phase*zeta)*((positionalCuts M).map (fun p => rowWeight q first p*
        (numer (sourceTable q) [1,2,3,4] ((afterWord first p).map sourceLabel)).2)).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro p _
    ring
  rw [he,five_BG_correction_BCJ q hq first M hp,mul_zero]

/-- Actual proper-channel obstruction at a legal integral-cone point. -/
def zero13Point : Kinematics := fun i => if i=1 then 0 else 1
theorem openCone_does_not_imply_properRegular :
    OpenCone zero13Point ∧ ¬ProperRegular (sourceTable zero13Point) [1,2,3,4] := by
  constructor
  · norm_num [OpenCone,zero13Point,Kinematics.s12,Kinematics.s13,Kinematics.s23,
      Kinematics.s24,Kinematics.s34,s123]
  · intro hr
    have hsub : ([1,3]:List ℕ).Sublist [1,2,3,4] := by decide
    have hz := hr [1,3] hsub (by decide) [1,3] (List.Sublist.refl _) (by decide)
    norm_num [sA,sp_sourceTable,sourceTable,finitePair,upperFinite,zero13Point,
      Kinematics.s13] at hz

end
end YMEYM.WorldsheetFiveKinematics20261005
