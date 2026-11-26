import YMEYM.WorldsheetFiveKinematics20261005

/-! Finite word constants obeying the actual three-slot linear weights vanish.
Four cone points are consequences of a whole-domain identity, not amplitude
samples. Full insertion U(1) supplies the omitted zero-weight slot. -/
namespace YMEYM.WorldsheetFiveConstant20261005
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open YMEYM.WorldsheetBCJPT20261005 YMEYM.WorldsheetFiveFubini20261005
open YMEYM.WorldsheetFiveBCJ20261005 YMEYM.WorldsheetBGU120261005
open YMEYM.WorldsheetFiveKinematics20261005

def basePoint : Kinematics := fun _ => 1
def incidentIndex (j : Fin 3) : Fin 5 := if j=0 then 0 else if j=1 then 2 else 3
def bumpPoint (j : Fin 3) : Kinematics := fun i => if i=incidentIndex j then 2 else 1

theorem basePoint_positive : PositiveCone basePoint := by intro i; norm_num [basePoint]
theorem bumpPoint_positive (j : Fin 3) : PositiveCone (bumpPoint j) := by
  intro i
  unfold bumpPoint
  split <;> norm_num

theorem incident_base (i : Fin 3) : incident basePoint i=1 := by
  fin_cases i <;> norm_num [incident,basePoint,Kinematics.s12,Kinematics.s23,Kinematics.s24]

theorem incident_bump (j i : Fin 3) : incident (bumpPoint j) i=if i=j then 2 else 1 := by
  fin_cases j <;> fin_cases i <;>
    norm_num [incident,bumpPoint,incidentIndex,Kinematics.s12,Kinematics.s23,Kinematics.s24]

theorem three_row_expand (q : Kinematics) (first a b : Fin 3)
    (d : List (Fin 4) → ℂ) :
    ((positionalCuts [a,b]).map (fun p => rowWeight q first p*d (afterWord first p))).sum=
      incident q first*d (afterWord first ([],[a,b]))+
      (incident q first+incident q a)*d (afterWord first ([a],[b]))+
      (incident q first+incident q a+incident q b)*d (afterWord first ([a,b],[])) := by
  simp [positionalCuts,rowWeight]
  ring

theorem three_constants_zero (d : List (Fin 4) → ℂ) (first a b : Fin 3)
    (hp : (first::[a,b]).Perm [0,1,2])
    (hb : ∀ q : Kinematics, PositiveCone q →
      ((positionalCuts [a,b]).map (fun p => rowWeight q first p*d (afterWord first p))).sum=0) :
    d (afterWord first ([],[a,b]))=0 ∧ d (afterWord first ([a],[b]))=0 ∧
      d (afterWord first ([a,b],[]))=0 := by
  have hn : (first::[a,b]).Nodup := hp.nodup_iff.mpr (by decide)
  have hfa : first≠a := by
    intro he
    apply (List.nodup_cons.mp hn).1
    simp [he]
  have hfb : first≠b := by
    intro he
    apply (List.nodup_cons.mp hn).1
    simp [he]
  have hab : a≠b := by
    intro he
    apply (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    simp [he]
  have h0 := hb basePoint basePoint_positive
  have hf := hb (bumpPoint first) (bumpPoint_positive first)
  have ha := hb (bumpPoint a) (bumpPoint_positive a)
  have hb' := hb (bumpPoint b) (bumpPoint_positive b)
  rw [three_row_expand] at h0 hf ha hb'
  simp only [incident_base] at h0
  simp only [incident_bump,ite_eq_right hfa.symm,ite_eq_right hfb.symm,
    ite_true] at hf
  simp only [incident_bump,ite_eq_right hfa,ite_eq_right hab.symm,
    ite_true] at ha
  simp only [incident_bump,ite_eq_right hfb,ite_eq_right hab,
    ite_true] at hb'
  refine ⟨?_,?_,?_⟩
  · linear_combination hf-ha
  · linear_combination ha-hb'
  · linear_combination hb'-h0

theorem list_length_two {ι : Type*} (M : List ι) (hm : M.length=2) :
    ∃ a b : ι, M=[a,b] := by
  cases M with
  | nil => simp at hm
  | cons a M =>
    cases M with
    | nil => simp at hm
    | cons b M =>
      have htail : M.length=0 := by simpa using hm
      have he : M=[] := by cases M <;> simp_all
      subst M
      exact ⟨a,b,rfl⟩

theorem full_row_constants_zero (d : List (Fin 4) → ℂ)
    (hb : ∀ q : Kinematics, PositiveCone q → ∀ first : Fin 3, ∀ M : List (Fin 3),
      (first::M).Perm [0,1,2] →
        ((positionalCuts M).map (fun p => rowWeight q first p*d (afterWord first p))).sum=0)
    (hu : ∀ first : Fin 3, ∀ M : List (Fin 3), (first::M).Perm [0,1,2] →
      d (beforeWord first M)+((positionalCuts M).map (fun p => d (afterWord first p))).sum=0)
    (first : Fin 3) (M : List (Fin 3)) (hp : (first::M).Perm [0,1,2]) :
    d (beforeWord first M)=0 ∧ ∀ p ∈ positionalCuts M, d (afterWord first p)=0 := by
  have hl : M.length=2 := by
    have h := hp.length_eq
    simp only [List.length_cons,List.length_nil] at h
    omega
  obtain ⟨a,b,rfl⟩ := list_length_two M hl
  obtain ⟨h0,h1,h2⟩ := three_constants_zero d first a b hp (fun q hq => hb q hq first [a,b] hp)
  constructor
  · have h := hu first [a,b] hp
    simpa [positionalCuts,h0,h1,h2] using h
  · intro p hcut
    simp [positionalCuts] at hcut
    rcases hcut with rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2

/-- Whole positive-domain BCJ plus full U(1) excludes every 24-word constant. -/
theorem constant_unique (d : List (Fin 4) → ℂ)
    (hb : ∀ q : Kinematics, PositiveCone q → ∀ first : Fin 3, ∀ M : List (Fin 3),
      (first::M).Perm [0,1,2] →
        ((positionalCuts M).map (fun p => rowWeight q first p*d (afterWord first p))).sum=0)
    (hu : ∀ first : Fin 3, ∀ M : List (Fin 3), (first::M).Perm [0,1,2] →
      d (beforeWord first M)+((positionalCuts M).map (fun p => d (afterWord first p))).sum=0) :
    ∀ W : List (Fin 4), W.Perm [0,1,2,3] → d W=0 := by
  intro W hW
  obtain ⟨first,M,hp,hslot⟩ := full_dictionary_extract W hW
  have hr := full_row_constants_zero d hb hu first M hp
  rcases hslot with rfl|⟨p,hcut,rfl⟩
  · exact hr.1
  · exact hr.2 p hcut

end
end YMEYM.WorldsheetFiveConstant20261005
