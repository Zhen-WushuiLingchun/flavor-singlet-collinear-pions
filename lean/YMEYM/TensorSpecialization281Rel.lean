import Mathlib
import YMEYM.TensorSeeds275

/-! Declaration-level pruned copy (声明级裁剪副本).
Original path `formal/continuations/tensor-specialization-281/TensorSpecialization281Rel.lean`.
Original SHA-256 `2e899fb137d51258ab8b2786277fd59fc50aac79edafeefddeb7439100d61e6d`. -/

set_option autoImplicit false

namespace YMEYM.TensorSpecialization281

open Matrix YMEYM.TensorGenerators275

structure LocalSpec (A F K : Type*) [CommRing A] [Field F] [Field K] where
  /-- The map into the (generic) field `F` (the packet's `ι`). -/
  iota : A →+* F
  /-- The map into the (special) field `K` (the packet's `ψ`). -/
  psi : A →+* K
  /-- Locality: an element whose `K`-value is nonzero is a unit of `A`. -/
  hunit : ∀ a : A, psi a ≠ 0 → IsUnit a

namespace LocalSpec

variable {A F K : Type*} [CommRing A] [Field F] [Field K]

def Rel (S : LocalSpec A F K) (x : F) (y : K) : Prop := ∃ a : A, S.iota a = x ∧ S.psi a = y

def RelV (S : LocalSpec A F K) {σ : Type*} (x : σ → F) (y : σ → K) : Prop := ∀ i, S.Rel (x i) (y i)

def RelM (S : LocalSpec A F K) {σ τ : Type*} (x : Matrix σ τ F) (y : Matrix σ τ K) : Prop :=
  ∀ i j, S.Rel (x i j) (y i j)

variable {S : LocalSpec A F K}

theorem Rel.zero : S.Rel 0 0 := ⟨0, map_zero _, map_zero _⟩

theorem Rel.ofNat (n : ℕ) [n.AtLeastTwo] : S.Rel (OfNat.ofNat n : F) (OfNat.ofNat n : K) :=
  ⟨OfNat.ofNat n, map_ofNat _ n, map_ofNat _ n⟩

theorem Rel.add {x x' : F} {y y' : K} (h : S.Rel x y) (h' : S.Rel x' y') : S.Rel (x + x') (y + y') := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨b, rfl, rfl⟩ := h'
  exact ⟨a + b, map_add _ _ _, map_add _ _ _⟩

theorem Rel.sub {x x' : F} {y y' : K} (h : S.Rel x y) (h' : S.Rel x' y') : S.Rel (x - x') (y - y') := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨b, rfl, rfl⟩ := h'
  exact ⟨a - b, map_sub _ _ _, map_sub _ _ _⟩

theorem Rel.mul {x x' : F} {y y' : K} (h : S.Rel x y) (h' : S.Rel x' y') : S.Rel (x * x') (y * y') := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨b, rfl, rfl⟩ := h'
  exact ⟨a * b, map_mul _ _ _, map_mul _ _ _⟩

theorem Rel.inv {x : F} {y : K} (h : S.Rel x y) (hy : y ≠ 0) : S.Rel x⁻¹ y⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨u, rfl⟩ := S.hunit a hy
  exact ⟨↑u⁻¹, map_units_inv S.iota u, map_units_inv S.psi u⟩

theorem Rel.div {x x' : F} {y y' : K} (h : S.Rel x y) (h' : S.Rel x' y') (hy : y' ≠ 0) :
    S.Rel (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (h'.inv hy)

theorem Rel.finset_sum {α : Type*} (s : Finset α) {f : α → F} {g : α → K}
    (h : ∀ x ∈ s, S.Rel (f x) (g x)) : S.Rel (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Rel.zero : S.Rel 0 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

section Vectors

variable {σ : Type*}

theorem RelV.zero : S.RelV (0 : σ → F) (0 : σ → K) := fun _ => Rel.zero

theorem RelV.add {x x' : σ → F} {y y' : σ → K} (h : S.RelV x y) (h' : S.RelV x' y') :
    S.RelV (x + x') (y + y') := fun i => (h i).add (h' i)

theorem RelV.sub {x x' : σ → F} {y y' : σ → K} (h : S.RelV x y) (h' : S.RelV x' y') :
    S.RelV (x - x') (y - y') := fun i => (h i).sub (h' i)

theorem RelV.smul {c : F} {d : K} {x : σ → F} {y : σ → K} (hc : S.Rel c d) (h : S.RelV x y) :
    S.RelV (c • x) (d • y) := fun i => hc.mul (h i)

theorem RelV.list_sum {α : Type*} (l : List α) {f : α → σ → F} {g : α → σ → K}
    (h : ∀ x ∈ l, S.RelV (f x) (g x)) : S.RelV (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => exact RelV.zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem RelV.dotProduct [Fintype σ] {x x' : σ → F} {y y' : σ → K} (h : S.RelV x y) (h' : S.RelV x' y') :
    S.Rel (x ⬝ᵥ x') (y ⬝ᵥ y') :=
  Rel.finset_sum Finset.univ fun i _ => (h i).mul (h' i)

end Vectors

section Matrices

variable {σ τ υ : Type*}

theorem RelM.zero : S.RelM (0 : Matrix σ τ F) (0 : Matrix σ τ K) := fun _ _ => Rel.zero

theorem RelM.add {x x' : Matrix σ τ F} {y y' : Matrix σ τ K} (h : S.RelM x y) (h' : S.RelM x' y') :
    S.RelM (x + x') (y + y') := fun i j => (h i j).add (h' i j)

theorem RelM.sub {x x' : Matrix σ τ F} {y y' : Matrix σ τ K} (h : S.RelM x y) (h' : S.RelM x' y') :
    S.RelM (x - x') (y - y') := fun i j => (h i j).sub (h' i j)

theorem RelM.smul {c : F} {d : K} {x : Matrix σ τ F} {y : Matrix σ τ K} (hc : S.Rel c d)
    (h : S.RelM x y) : S.RelM (c • x) (d • y) := fun i j => hc.mul (h i j)

theorem RelM.mul [Fintype τ] {x : Matrix σ τ F} {y : Matrix σ τ K} {x' : Matrix τ υ F}
    {y' : Matrix τ υ K} (h : S.RelM x y) (h' : S.RelM x' y') : S.RelM (x * x') (y * y') :=
  fun i j => Rel.finset_sum Finset.univ fun k _ => (h i k).mul (h' k j)

theorem RelM.mulVec [Fintype τ] {x : Matrix σ τ F} {y : Matrix σ τ K} {v : τ → F} {w : τ → K}
    (h : S.RelM x y) (hv : S.RelV v w) : S.RelV (x *ᵥ v) (y *ᵥ w) :=
  fun i => RelV.dotProduct (fun k => h i k) hv

theorem RelV.vecMulVec {v : σ → F} {w : σ → K} {v' : τ → F} {w' : τ → K} (h : S.RelV v w)
    (h' : S.RelV v' w') : S.RelM (vecMulVec v v') (vecMulVec w w') :=
  fun i j => (h i).mul (h' j)

theorem RelM.trace [Fintype σ] {x : Matrix σ σ F} {y : Matrix σ σ K} (h : S.RelM x y) :
    S.Rel (Matrix.trace x) (Matrix.trace y) :=
  Rel.finset_sum Finset.univ fun i _ => h i i

theorem RelM.list_sum {α : Type*} (l : List α) {f : α → Matrix σ τ F} {g : α → Matrix σ τ K}
    (h : ∀ x ∈ l, S.RelM (f x) (g x)) : S.RelM (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => exact RelM.zero
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem a hx))

end Matrices

end LocalSpec

section Elementary

open LocalSpec

variable {A F K : Type*} [CommRing A] [Field F] [Field K] {S : LocalSpec A F K} {σ : Type*} [Fintype σ]

theorem rel_dot {GF : Matrix σ σ F} {GK : Matrix σ σ K} {a b : σ → F} {a' b' : σ → K}
    (hG : S.RelM GF GK) (ha : S.RelV a a') (hb : S.RelV b b') : S.Rel (dot GF a b) (dot GK a' b') :=
  ha.dotProduct (hG.mulVec hb)

omit [Fintype σ] in
theorem relV_mom {pF : ℕ → σ → F} {pK : ℕ → σ → K} (hp : ∀ i, S.RelV (pF i) (pK i)) (w : List ℕ) :
    S.RelV (mom pF w) (mom pK w) :=
  RelV.list_sum w fun i _ => hp i

omit [Fintype σ] in
theorem relM_wedge {a b : σ → F} {a' b' : σ → K} (ha : S.RelV a a') (hb : S.RelV b b') :
    S.RelM (wedge a b) (wedge a' b') :=
  (ha.vecMulVec hb).sub (hb.vecMulVec ha)

theorem relV_bin {GF : Matrix σ σ F} {GK : Matrix σ σ K} {a b pa pb : σ → F} {a' b' pa' pb' : σ → K}
    (hG : S.RelM GF GK) (ha : S.RelV a a') (hb : S.RelV b b') (hpa : S.RelV pa pa')
    (hpb : S.RelV pb pb') : S.RelV (bin GF a b pa pb) (bin GK a' b' pa' pb') := by
  unfold bin
  exact ((RelV.smul (rel_dot hG ha hb) (hpa.sub hpb)).add
    (RelV.smul ((Rel.ofNat 2).mul (rel_dot hG ha hpb)) hb)).sub
    (RelV.smul ((Rel.ofNat 2).mul (rel_dot hG hb hpa)) ha)

theorem relV_tri {GF : Matrix σ σ F} {GK : Matrix σ σ K} {a b c : σ → F} {a' b' c' : σ → K}
    (hG : S.RelM GF GK) (ha : S.RelV a a') (hb : S.RelV b b') (hc : S.RelV c c') :
    S.RelV (tri GF a b c) (tri GK a' b' c') := by
  unfold tri
  exact ((RelV.smul ((Rel.ofNat 2).mul (rel_dot hG ha hc)) hb).sub (RelV.smul (rel_dot hG ha hb) hc)).sub
    (RelV.smul (rel_dot hG hb hc) ha)

theorem rel_t8 {a b c d : Matrix σ σ F} {a' b' c' d' : Matrix σ σ K} (ha : S.RelM a a')
    (hb : S.RelM b b') (hc : S.RelM c c') (hd : S.RelM d d') :
    S.Rel (t8 a b c d) (t8 a' b' c' d') := by
  unfold t8
  refine ((Rel.ofNat 8).mul ?_).sub ((Rel.ofNat 2).mul ?_)
  · exact ((((ha.mul hb).mul hc).mul hd).add (((ha.mul hc).mul hb).mul hd)).add
      (((ha.mul hc).mul hd).mul hb) |>.trace
  · exact (((ha.mul hb).trace.mul (hc.mul hd).trace).add ((ha.mul hc).trace.mul (hb.mul hd).trace)).add
      ((ha.mul hd).trace.mul (hb.mul hc).trace)

end Elementary

section Words

theorem infix_of_mem_splits2 {w : List ℕ} {xy : List ℕ × List ℕ} (h : xy ∈ splits2 w) :
    xy.1 <:+: w ∧ xy.2 <:+: w := by
  obtain ⟨hcat, _, _⟩ := mem_splits2.1 h
  rw [← hcat]
  exact ⟨(List.prefix_append _ _).isInfix, (List.suffix_append _ _).isInfix⟩

theorem infix_of_mem_splits3 {w : List ℕ} {xyz : List ℕ × List ℕ × List ℕ} (h : xyz ∈ splits3 w) :
    xyz.1 <:+: w ∧ xyz.2.1 <:+: w ∧ xyz.2.2 <:+: w := by
  obtain ⟨hcat, _, _, _⟩ := mem_splits3.1 h
  rw [← hcat]
  refine ⟨?_, List.infix_append _ _ _, (List.suffix_append _ _).isInfix⟩
  rw [List.append_assoc]
  exact (List.prefix_append _ _).isInfix

end Words

end YMEYM.TensorSpecialization281
