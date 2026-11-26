import YMEYM.BGInteriorInsertion20261008
import YMEYM.BGInteriorCurrentTransfer20261008

/-! The existing signed BG vertex polynomials are linear in each first-word
row. These algebraic dictionaries retain both truncated components and all
original cubic/quartic signs. -/
noncomputable section
namespace YMEYM.BGInteriorVertexRow20261008
set_option autoImplicit false
set_option maxHeartbeats 6000000
open DiskPeriodBG BGRightCut140 BGInteriorVertexCut20261008 CayleySoftRegular ChiralSoftRegular
variable {K : Type*} [Field K]

def rowScale {n : ℕ} (d : K) (r : Fin n) (M : Fin n → Fin n → K × K) :
    Fin n → Fin n → K × K :=
  fun i j => if i = r then (d * (M i j).1,d * (M i j).2) else M i j

def rowProduct {n : ℕ} (v : K × K) (r : Fin n) (M : Fin n → Fin n → K × K) :
    Fin n → Fin n → K × K :=
  fun i j => if i = r then truncatedProduct v (M i j) else M i j

def quadMatrix (M : Fin 2 → Fin 2 → K × K) : K × K :=
  truncatedProduct (M 0 0) (M 1 1) - truncatedProduct (M 0 1) (M 1 0)

def cubMatrix (x y : K) (M : Fin 3 → Fin 3 → K × K) : K × K :=
  (0,x *
      ((M 0 0).1 * (M 1 2).1 * (M 2 1).1
        - (M 0 0).1 * (M 1 1).1 * (M 2 2).1
        + (M 0 2).1 * (M 1 0).1 * (M 2 1).1
        - (M 0 2).1 * (M 1 1).1 * (M 2 0).1)
    + y *
      ((M 0 1).1 * (M 1 0).1 * (M 2 2).1
        - (M 0 0).1 * (M 1 1).1 * (M 2 2).1
        + (M 0 1).1 * (M 1 2).1 * (M 2 0).1
        - (M 0 2).1 * (M 1 1).1 * (M 2 0).1))

def quartMatrix (M : Fin 4 → Fin 4 → K × K) : K × K :=
  (0,(M 0 0).1 * (M 1 1).1 * (M 2 3).1 * (M 3 2).1
        - (M 0 0).1 * (M 1 1).1 * (M 2 2).1 * (M 3 3).1
        + (M 0 0).1 * (M 1 2).1 * (M 2 1).1 * (M 3 3).1
        - (M 0 0).1 * (M 1 3).1 * (M 2 1).1 * (M 3 2).1
        + (M 0 1).1 * (M 1 0).1 * (M 2 2).1 * (M 3 3).1
        - (M 0 1).1 * (M 1 0).1 * (M 2 3).1 * (M 3 2).1
        - (M 0 1).1 * (M 1 2).1 * (M 2 0).1 * (M 3 3).1
        + (M 0 1).1 * (M 1 3).1 * (M 2 0).1 * (M 3 2).1
        - (M 0 2).1 * (M 1 0).1 * (M 2 3).1 * (M 3 1).1
        + (M 0 2).1 * (M 1 1).1 * (M 2 3).1 * (M 3 0).1
        + (M 0 2).1 * (M 1 3).1 * (M 2 0).1 * (M 3 1).1
        - (M 0 2).1 * (M 1 3).1 * (M 2 1).1 * (M 3 0).1
        + (M 0 3).1 * (M 1 0).1 * (M 2 2).1 * (M 3 1).1
        - (M 0 3).1 * (M 1 1).1 * (M 2 2).1 * (M 3 0).1
        - (M 0 3).1 * (M 1 2).1 * (M 2 0).1 * (M 3 1).1
        + (M 0 3).1 * (M 1 2).1 * (M 2 1).1 * (M 3 0).1)

theorem quadMatrix_row_scale (v : K) (r : Fin 2)
    (M : Fin 2 → Fin 2 → K × K) :
    quadMatrix (rowScale v r M) = (v * (quadMatrix M).1,v * (quadMatrix M).2) := by
  fin_cases r <;> ext <;> simp [quadMatrix,rowScale,truncatedProduct] <;> ring

theorem quadMatrix_row_product (v : K × K) (r : Fin 2)
    (M : Fin 2 → Fin 2 → K × K) :
    quadMatrix (rowProduct v r M) = truncatedProduct v (quadMatrix M) := by
  fin_cases r <;> ext <;> simp [quadMatrix,rowProduct,truncatedProduct] <;> ring

theorem cubMatrix_row_scale (x y : K) (v : K) (r : Fin 3)
    (M : Fin 3 → Fin 3 → K × K) :
    cubMatrix x y (rowScale v r M) = (v * (cubMatrix x y M).1,v * (cubMatrix x y M).2) := by
  fin_cases r <;> ext <;> simp [cubMatrix,rowScale] <;> ring

theorem cubMatrix_row_product (x y : K) (v : K × K) (r : Fin 3)
    (M : Fin 3 → Fin 3 → K × K) :
    cubMatrix x y (rowProduct v r M) = truncatedProduct v (cubMatrix x y M) := by
  fin_cases r <;> ext <;> simp [cubMatrix,rowProduct,truncatedProduct] <;> ring

theorem quartMatrix_row_scale (v : K) (r : Fin 4)
    (M : Fin 4 → Fin 4 → K × K) :
    quartMatrix (rowScale v r M) = (v * (quartMatrix M).1,v * (quartMatrix M).2) := by
  fin_cases r <;> ext <;> simp [quartMatrix,rowScale] <;> ring

theorem quartMatrix_row_product (v : K × K) (r : Fin 4)
    (M : Fin 4 → Fin 4 → K × K) :
    quartMatrix (rowProduct v r M) = truncatedProduct v (quartMatrix M) := by
  fin_cases r <;> ext <;> simp [quartMatrix,rowProduct,truncatedProduct] <;> ring

theorem quadMatrix_specializes
    (L : Fin 2 → Fin 2 → LaurentSeries K × LaurentSeries K)
    (M : Fin 2 → Fin 2 → K × K) (h : ∀ i j, SpecPair (L i j) (M i j)) :
    SpecPair (quadMatrix L) (quadMatrix M) := by
  unfold quadMatrix
  simpa only [sub_eq_add_neg] using
    specPair_add (specPair_truncatedProduct (h 0 0) (h 1 1))
      (specPair_neg (specPair_truncatedProduct (h 0 1) (h 1 0)))

theorem cubMatrix_specializes (x y : LaurentSeries K) (a b : K)
    (L : Fin 3 → Fin 3 → LaurentSeries K × LaurentSeries K)
    (M : Fin 3 → Fin 3 → K × K) (hx : Specializes x a) (hy : Specializes y b)
    (h : ∀ i j, SpecPair (L i j) (M i j)) :
    SpecPair (cubMatrix x y L) (cubMatrix a b M) := by
  constructor
  · exact specializes_zero
  · unfold cubMatrix
    repeat' first
      | apply specializes_add
      | apply specializes_sub
      | apply specializes_mul
      | exact hx
      | exact hy
      | exact (h _ _).1

theorem quartMatrix_specializes
    (L : Fin 4 → Fin 4 → LaurentSeries K × LaurentSeries K)
    (M : Fin 4 → Fin 4 → K × K) (h : ∀ i j, SpecPair (L i j) (M i j)) :
    SpecPair (quartMatrix L) (quartMatrix M) := by
  constructor
  · exact specializes_zero
  · unfold quartMatrix
    repeat' first
      | apply specializes_add
      | apply specializes_sub
      | apply specializes_mul
      | exact (h _ _).1

/-- A vertex cut follows from one row of current induction data; the RHS
is algebraically derived from the same signed vertex polynomial. -/
theorem quadMatrix_row_cut (d : LaurentSeries K) (inner : K × K) (r : Fin 2)
    (L : Fin 2 → Fin 2 → LaurentSeries K × LaurentSeries K)
    (M : Fin 2 → Fin 2 → K × K) 
    (h : ∀ i j, SpecPair (rowScale d r L i j) (rowProduct inner r M i j)) :
    SpecPair (scaledPair d (quadMatrix L))
      (truncatedProduct inner (quadMatrix M)) := by
  have he := quadMatrix_specializes (rowScale d r L) (rowProduct inner r M) h
  simpa only [quadMatrix_row_scale,quadMatrix_row_product,scaledPair] using he

/-- A vertex cut follows from one row of current induction data; the RHS
is algebraically derived from the same signed vertex polynomial. -/
theorem cubMatrix_row_cut (x y : LaurentSeries K) (a b : K) (d : LaurentSeries K) (inner : K × K) (r : Fin 3)
    (L : Fin 3 → Fin 3 → LaurentSeries K × LaurentSeries K)
    (M : Fin 3 → Fin 3 → K × K) (hx : Specializes x a) (hy : Specializes y b) 
    (h : ∀ i j, SpecPair (rowScale d r L i j) (rowProduct inner r M i j)) :
    SpecPair (scaledPair d (cubMatrix x y L))
      (truncatedProduct inner (cubMatrix a b M)) := by
  have he := cubMatrix_specializes x y a b (rowScale d r L) (rowProduct inner r M) hx hy h
  simpa only [cubMatrix_row_scale,cubMatrix_row_product,scaledPair] using he

/-- A vertex cut follows from one row of current induction data; the RHS
is algebraically derived from the same signed vertex polynomial. -/
theorem quartMatrix_row_cut (d : LaurentSeries K) (inner : K × K) (r : Fin 4)
    (L : Fin 4 → Fin 4 → LaurentSeries K × LaurentSeries K)
    (M : Fin 4 → Fin 4 → K × K) 
    (h : ∀ i j, SpecPair (rowScale d r L i j) (rowProduct inner r M i j)) :
    SpecPair (scaledPair d (quartMatrix L))
      (truncatedProduct inner (quartMatrix M)) := by
  have he := quartMatrix_specializes (rowScale d r L) (rowProduct inner r M) h
  simpa only [quartMatrix_row_scale,quartMatrix_row_product,scaledPair] using he


open BGInteriorInsertion20261008 BGInteriorExpansion20261008

def child2 (a : List ℕ × List ℕ) : Fin 2 → List ℕ := ![a.1,a.2]

theorem child2_mem (a : List ℕ × List ℕ) (i : Fin 2) : child2 a i ∈ pack2 a := by
  fin_cases i <;> simp [child2,pack2]

theorem child2_get (a : List ℕ × List ℕ) (i : Fin 2) :
    child2 a i = (pack2 a).get ⟨i.val,by simpa only [pack2,List.length_cons,List.length_nil] using i.isLt⟩ := by
  fin_cases i <;> rfl

theorem child2_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ) (i : Fin 2) :
    child2 (inflate2 I q a) i = inflateCut I q (child2 a i) := by
  fin_cases i <;> rfl

/-- Indexing only exposes the original tuple children, without changing the
vertex polynomial. -/
def matrix2 (ph : List ℕ → List ℕ → K × K) (a b : List ℕ × List ℕ) :
    Fin 2 → Fin 2 → K × K := fun i j => ph (child2 a i) (child2 b j)

theorem child2_exists_node (A : List ℕ) (q : ℕ) (a : List ℕ × List ℕ)
    (ha : a ∈ decomp2 A) (hq : q ∈ A) : ∃ i, q ∈ child2 a i := by
  have hv : ValidParts 2 A (pack2 a) :=
    (mem_parts2_iff A _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [← hv.2.2] at hq
  simp only [pack2,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append] at hq
  rcases hq with h0 | h1
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩

theorem child2_disjoint (A : List ℕ) (a : List ℕ × List ℕ)
    (ha : a ∈ decomp2 A) (hA : A.Nodup) (i j : Fin 2) (hne : i ≠ j) :
    (child2 a i).Disjoint (child2 a j) := by
  have hv : ValidParts 2 A (pack2 a) :=
    (mem_parts2_iff A _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hd : (pack2 a).Pairwise List.Disjoint :=
    (List.nodup_flatten.mp (hv.2.2 ▸ hA)).2
  rw [child2_get,child2_get]
  rcases lt_or_gt_of_ne (by intro he; exact hne (Fin.ext he)) with hlt | hgt
  · exact hd.rel_get_of_lt hlt
  · exact (hd.rel_get_of_lt hgt).symm

def child3 (a : List ℕ × List ℕ × List ℕ) : Fin 3 → List ℕ := ![a.1,a.2.1,a.2.2]

theorem child3_mem (a : List ℕ × List ℕ × List ℕ) (i : Fin 3) : child3 a i ∈ pack3 a := by
  fin_cases i <;> simp [child3,pack3]

theorem child3_get (a : List ℕ × List ℕ × List ℕ) (i : Fin 3) :
    child3 a i = (pack3 a).get ⟨i.val,by simpa only [pack3,List.length_cons,List.length_nil] using i.isLt⟩ := by
  fin_cases i <;> rfl

theorem child3_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ) (i : Fin 3) :
    child3 (inflate3 I q a) i = inflateCut I q (child3 a i) := by
  fin_cases i <;> rfl

/-- Indexing only exposes the original tuple children, without changing the
vertex polynomial. -/
def matrix3 (ph : List ℕ → List ℕ → K × K) (a b : List ℕ × List ℕ × List ℕ) :
    Fin 3 → Fin 3 → K × K := fun i j => ph (child3 a i) (child3 b j)

theorem child3_exists_node (A : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp3 A) (hq : q ∈ A) : ∃ i, q ∈ child3 a i := by
  have hv : ValidParts 3 A (pack3 a) :=
    (mem_parts3_iff A _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [← hv.2.2] at hq
  simp only [pack3,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append] at hq
  rcases hq with h0 | h1 | h2
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩
  · exact ⟨2,h2⟩

theorem child3_disjoint (A : List ℕ) (a : List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp3 A) (hA : A.Nodup) (i j : Fin 3) (hne : i ≠ j) :
    (child3 a i).Disjoint (child3 a j) := by
  have hv : ValidParts 3 A (pack3 a) :=
    (mem_parts3_iff A _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hd : (pack3 a).Pairwise List.Disjoint :=
    (List.nodup_flatten.mp (hv.2.2 ▸ hA)).2
  rw [child3_get,child3_get]
  rcases lt_or_gt_of_ne (by intro he; exact hne (Fin.ext he)) with hlt | hgt
  · exact hd.rel_get_of_lt hlt
  · exact (hd.rel_get_of_lt hgt).symm

def child4 (a : List ℕ × List ℕ × List ℕ × List ℕ) : Fin 4 → List ℕ := ![a.1,a.2.1,a.2.2.1,a.2.2.2]

theorem child4_mem (a : List ℕ × List ℕ × List ℕ × List ℕ) (i : Fin 4) : child4 a i ∈ pack4 a := by
  fin_cases i <;> simp [child4,pack4]

theorem child4_get (a : List ℕ × List ℕ × List ℕ × List ℕ) (i : Fin 4) :
    child4 a i = (pack4 a).get ⟨i.val,by simpa only [pack4,List.length_cons,List.length_nil] using i.isLt⟩ := by
  fin_cases i <;> rfl

theorem child4_inflate (I : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ × List ℕ) (i : Fin 4) :
    child4 (inflate4 I q a) i = inflateCut I q (child4 a i) := by
  fin_cases i <;> rfl

/-- Indexing only exposes the original tuple children, without changing the
vertex polynomial. -/
def matrix4 (ph : List ℕ → List ℕ → K × K) (a b : List ℕ × List ℕ × List ℕ × List ℕ) :
    Fin 4 → Fin 4 → K × K := fun i j => ph (child4 a i) (child4 b j)

theorem child4_exists_node (A : List ℕ) (q : ℕ) (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 A) (hq : q ∈ A) : ∃ i, q ∈ child4 a i := by
  have hv : ValidParts 4 A (pack4 a) :=
    (mem_parts4_iff A _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [← hv.2.2] at hq
  simp only [pack4,List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_append] at hq
  rcases hq with h0 | h1 | h2 | h3
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩
  · exact ⟨2,h2⟩
  · exact ⟨3,h3⟩

theorem child4_disjoint (A : List ℕ) (a : List ℕ × List ℕ × List ℕ × List ℕ)
    (ha : a ∈ decomp4 A) (hA : A.Nodup) (i j : Fin 4) (hne : i ≠ j) :
    (child4 a i).Disjoint (child4 a j) := by
  have hv : ValidParts 4 A (pack4 a) :=
    (mem_parts4_iff A _).mp (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have hd : (pack4 a).Pairwise List.Disjoint :=
    (List.nodup_flatten.mp (hv.2.2 ▸ hA)).2
  rw [child4_get,child4_get]
  rcases lt_or_gt_of_ne (by intro he; exact hne (Fin.ext he)) with hlt | hgt
  · exact hd.rel_get_of_lt hlt
  · exact (hd.rel_get_of_lt hgt).symm

theorem quadTerm_matrix (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ) : quadTerm ph a b = quadMatrix (matrix2 ph a b) := rfl

theorem actualVertex3_matrix (s : ℕ → ℕ → K) (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ × List ℕ) :
    actualVertex3 s ph a b = cubMatrix (kdot s a.1 a.2.1) (kdot s a.2.1 a.2.2)
      (matrix3 ph a b) := rfl

theorem actualVertex4_matrix (ph : List ℕ → List ℕ → K × K)
    (a b : List ℕ × List ℕ × List ℕ × List ℕ) :
    actualVertex4 ph a b = quartMatrix (matrix4 ph a b) := rfl


omit [Field K] in
theorem matrix2_inflate (ph : List ℕ → List ℕ → K × K)
    (I J : List ℕ) (q : ℕ) (a b : List ℕ × List ℕ) :
    matrix2 ph (inflate2 I q a) (inflate2 J q b) =
      fun i j => ph (inflateCut I q (child2 a i)) (inflateCut J q (child2 b j)) := by
  funext i j
  simp only [matrix2,child2_inflate]

omit [Field K] in
theorem matrix3_inflate (ph : List ℕ → List ℕ → K × K)
    (I J : List ℕ) (q : ℕ) (a b : List ℕ × List ℕ × List ℕ) :
    matrix3 ph (inflate3 I q a) (inflate3 J q b) =
      fun i j => ph (inflateCut I q (child3 a i)) (inflateCut J q (child3 b j)) := by
  funext i j
  simp only [matrix3,child3_inflate]

omit [Field K] in
theorem matrix4_inflate (ph : List ℕ → List ℕ → K × K)
    (I J : List ℕ) (q : ℕ) (a b : List ℕ × List ℕ × List ℕ × List ℕ) :
    matrix4 ph (inflate4 I q a) (inflate4 J q b) =
      fun i j => ph (inflateCut I q (child4 a i)) (inflateCut J q (child4 b j)) := by
  funext i j
  simp only [matrix4,child4_inflate]

end YMEYM.BGInteriorVertexRow20261008
