import YMEYM.CayleyCyclicArcSupport20261014
import YMEYM.SquarefreeTraceCongruence20261014
import YMEYM.ArcPositionPolynomial20261014
import YMEYM.CyclicColorEvaluation20261014

/- Declaration-level pruned copy (声明级裁剪副本) from `formal/releases/extension-bridge-20261016/YMEYM/CurrentPositionDictionary20261014.lean`.
Original SHA-256 `acc7c69d7bfe8dd8da522a0be5b8c6989158433289be0d5dc578d4aade1019fa`. -/

set_option autoImplicit false

set_option maxHeartbeats 0

open scoped BigOperators Classical

namespace YMEYM.ActualCurrentTraceBridge20261014

open MvPolynomial
open YMEYM.CyclicColorEvaluation20261014
open YMEYM.PolynomialProperOrder20261014
open YMEYM.CycleArcCombinatorics20261014

noncomputable section

variable {R : Type*} [CommRing R] {h : ℕ} [NeZero h]

abbrev cycleEquiv (h : ℕ) [NeZero h] : Fin h ≃ ZMod h :=
  YMEYM.CyclicCurrentTraceAssembly20261014.positionEquiv h

def pushDegree (d : Fin h →₀ ℕ) : ZMod h →₀ ℕ :=
  Finsupp.equivMapDomain (cycleEquiv h) d

def pullDegree (d : ZMod h →₀ ℕ) : Fin h →₀ ℕ :=
  Finsupp.equivMapDomain (cycleEquiv h).symm d

def cycleRename (p : MvPolynomial (Fin h) R) : MvPolynomial (ZMod h) R :=
  rename (cycleEquiv h) p

@[simp] theorem pushDegree_apply (d : Fin h →₀ ℕ) (z : ZMod h) :
    pushDegree d z = d ((cycleEquiv h).symm z) := rfl

@[simp] theorem pullDegree_apply (d : ZMod h →₀ ℕ) (i : Fin h) :
    pullDegree d i = d (cycleEquiv h i) := rfl

@[simp] theorem push_pull (d : ZMod h →₀ ℕ) : pushDegree (pullDegree d)=d := by
  ext z
  simp

@[simp] theorem pull_push (d : Fin h →₀ ℕ) : pullDegree (pushDegree d)=d := by
  ext i
  simp

theorem cycle_advance (i : Fin h) (m : ℕ) :
    cycleEquiv h (advance i m)=cycleEquiv h i+(m : ZMod h) := by
  simp [cycleEquiv,YMEYM.CyclicCurrentTraceAssembly20261014.positionEquiv,
    advance,Fin.val_add,Fin.val_natCast,Nat.cast_add]

theorem push_path (i : Fin h) (m : ℕ) :
    pushDegree (pathDegree i m)=
      YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree (cycleEquiv h i) m := by
  ext z
  simp only [pushDegree_apply,pathDegree,YMEYM.CyclicCurrentTraceAssembly20261014.pathDegree,
    Finsupp.finsetSum_apply,Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro k _
  have he : advance i k.val=(cycleEquiv h).symm z ↔
      cycleEquiv h i+(k.val : ZMod h)=z := by
    rw [← cycle_advance]
    exact (cycleEquiv h).eq_symm_apply
  simp only [he]

theorem push_top : pushDegree (allDegree h)=
    YMEYM.CyclicCurrentTraceAssembly20261014.topDegree h := by
  ext z
  simp [allDegree,Finsupp.finsetSum_apply,Finsupp.single_apply,
    YMEYM.CyclicCurrentTraceAssembly20261014.topDegree_apply]

theorem cycleRename_coefficient (p : MvPolynomial (Fin h) R) (d : Fin h →₀ ℕ) :
    (cycleRename p).coeff (pushDegree d)=p.coeff d := by
  simpa only [cycleRename,pushDegree,Finsupp.equivMapDomain_eq_mapDomain] using
    coeff_rename_mapDomain (cycleEquiv h) (cycleEquiv h).injective p d

theorem cycleRename_pull_coefficient (p : MvPolynomial (Fin h) R) (d : ZMod h →₀ ℕ) :
    (cycleRename p).coeff d=p.coeff (pullDegree d) := by
  simpa using cycleRename_coefficient p (pullDegree d)

def cycleMatrix (M : Matrix (Fin h) (Fin h) (MvPolynomial (Fin h) R)) :
    YMEYM.CyclicCurrentTraceAssembly20261014.ColorMatrix R h :=
  Matrix.of fun s t => cycleRename (M ((cycleEquiv h).symm s) ((cycleEquiv h).symm t))

theorem cycleMatrix_mul (M N : Matrix (Fin h) (Fin h) (MvPolynomial (Fin h) R)) :
    cycleMatrix (M*N)=cycleMatrix M*cycleMatrix N := by
  apply Matrix.ext
  intro s t
  simp only [cycleMatrix,Matrix.of_apply,Matrix.mul_apply,cycleRename,map_sum,map_mul]
  exact ((cycleEquiv h).symm.sum_comp
    (fun k => rename (cycleEquiv h) (M ((cycleEquiv h).symm s) k)*
      rename (cycleEquiv h) (N k ((cycleEquiv h).symm t)))).symm

theorem cycleMatrix_one : cycleMatrix (1 : Matrix (Fin h) (Fin h) (MvPolynomial (Fin h) R))=1 := by
  ext s t
  simp [cycleMatrix,cycleRename,Matrix.one_apply]

theorem cycleMatrix_list_product (ms : List (Matrix (Fin h) (Fin h) (MvPolynomial (Fin h) R))) :
    cycleMatrix ms.prod=(ms.map cycleMatrix).prod := by
  induction ms with
  | nil => exact cycleMatrix_one
  | cons M ms ih => simp only [List.prod_cons,List.map_cons,cycleMatrix_mul,ih]

end

end YMEYM.ActualCurrentTraceBridge20261014

