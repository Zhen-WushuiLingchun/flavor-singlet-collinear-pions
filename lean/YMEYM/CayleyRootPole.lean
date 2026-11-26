import YMEYM.CayleySingleSoft

/-!
# Exact cancellation of the two root-adjacent soft poles

Local repaired continuation; fresh verification is recorded in verification.json.
The identities use the accepted `term`, `curr`, `numer` and `vertex` over an
arbitrary field, without a soft-expansion or cyclicity premise.
The length of the hard word is arbitrary. Symmetry of the bilinear form is not
needed for these local algebraic identities.
-/
namespace YMEYM.CayleyRootPole
set_option autoImplicit false

noncomputable section
open CayleyTrees CayleySingleSoft

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (B : V →ₗ[F] V →ₗ[F] F)

theorem null_quad_affine (h P : V) (t : F)
    (hh : B h h=0) (hP : B P P=0) :
    B (h+t•P) (h+t•P) = t*B (h+P) (h+P) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hh,hP]
  ring

theorem quartic_vertex (u v w : List V) :
    vertex B [u,v,w] = -B (total u+total w) (total u+total w) := by
  simp [vertex,oddSum,alt,total]

theorem left_prop (L : List V) (h P : V)
    (hcons : total L+h+P=0) : prop B L = B (h+P) (h+P) := by
  have hsum : total L = -(h+P) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc] using hcons
  simp [prop,hsum]
  ring

/-- The left exceptional summand is (1-z) times its amputated hard numerator.
The hypothesis `prop B L ≠ 0` is over the Laurent FIELD in the application;
it does not require a nonzero constant coefficient. -/
theorem left_root_term (L : List V) (h P : V) (z : F)
    (hlen : L.length ≠ 1) (hcons : total L+h+P=0)
    (hh : B h h=0) (hP : B P P=0) (hd : prop B L ≠ 0) :
    term B [L,[h],[z•P]] = (1-z)*numer B L := by
  have hsum : total L = -(h+P) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_assoc] using hcons
  have hs : total L+z•P = -(h+(1-z)•P) := by
    rw [hsum,sub_smul,one_smul]
    abel
  have hv : vertex B [L,[h],[z•P]] = -(1-z)*prop B L := by
    rw [quartic_vertex]
    simp only [total,List.sum_singleton] at hs ⊢
    rw [hs]
    simp only [map_neg,LinearMap.neg_apply,neg_neg]
    rw [null_quad_affine B h P (1-z) hh hP, ← left_prop B L h P hcons]
    ring
  rw [term,hv]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    curr_singleton,mul_one]
  rw [curr_of_length_ne_one B hlen]
  field_simp [hd]
  <;> ring

/-- The right exceptional summand is z times its amputated hard numerator. -/
theorem right_root_term (h : V) (R : List V) (P : V) (z : F)
    (hlen : R.length ≠ 1) (hcons : h+total R+P=0)
    (hh : B h h=0) (hP : B P P=0) (hd : prop B R ≠ 0) :
    term B [[h],R,[z•P]] = z*numer B R := by
  have hcons' : total R+h+P=0 := by simpa only [add_comm (total R) h] using hcons
  have hv : vertex B [[h],R,[z•P]] = -z*prop B R := by
    rw [quartic_vertex]
    simp only [total,List.sum_singleton]
    rw [null_quad_affine B h P z hh hP, ← left_prop B R h P hcons']
    ring
  rw [term,hv]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    curr_singleton,mul_one,one_mul]
  rw [curr_of_length_ne_one B hlen]
  field_simp [hd]
  <;> ring

/-- The algebraic ingredient in a vertex rerooting proof. The two cyclic
alternating sums are negatives, hence give the same vertex weight. -/
theorem complementary_square (u v : V) (h : u+v=0) : B u u=B v v := by
  have hu : u = -v := eq_neg_of_add_eq_zero_left h
  simp [hu]

end
end YMEYM.CayleyRootPole
