import YMEYM.DRWordSeries20261018

/-! Universal right Maurer--Cartan and marked-variation identities in the
actual word-derivative algebra. The only algebraic premises are explicit
two-sided inverses. No current/EOM, Ward, regularity or target amplitude
identity is assumed by these master identities. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.Maurer
open WordSeries
variable {K : Type*} [CommRing K]

def comm (a b : Series K) : Series K := a*b-b*a
def J (U V : Series K) (p : ℕ → K) : Series K := diff p U * V
def omega (U V : Series K) (mark : ℕ → K) : Series K := diff mark U * V

theorem diff_inverse (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (p : ℕ → K) : diff p V = -(V*diff p U*V) := by
  have h := congrArg (diff p) hUV
  rw [diff_mul,diff_one] at h
  have h' := congrArg (fun a => V*a) h
  simp only [mul_add,←mul_assoc,hVU,one_mul,mul_zero] at h'
  exact eq_neg_of_add_eq_zero_right h'

/-- Right MC orientation; its sign is fixed before the BG comparison. -/
theorem right_maurer (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (p q : ℕ → K) : diff p (J U V q)-diff q (J U V p)=comm (J U V p) (J U V q) := by
  unfold J comm
  rw [diff_mul,diff_mul,diff_inverse U V hUV hVU p,diff_inverse U V hUV hVU q,
    diff_comm p q U]
  noncomm_ring

/-- `delta J = D Omega - [J,Omega]`, keeping the noncommutative order. -/
theorem marked_maurer (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (mark p : ℕ → K) : diff mark (J U V p)=diff p (omega U V mark)-comm (J U V p) (omega U V mark) := by
  unfold J omega comm
  rw [diff_mul,diff_mul,diff_inverse U V hUV hVU mark,diff_inverse U V hUV hVU p,
    diff_comm mark p U]
  noncomm_ring

theorem diff_commutator (p : ℕ → K) (a b : Series K) :
    diff p (comm a b)=comm (diff p a) b+comm a (diff p b) := by
  simp only [comm,diff_sub,diff_mul]
  noncomm_ring

/-- One diagonal term of the vector BG master, with the divergence residual.
The sum over metric coordinates is performed only after this identity. -/
theorem vector_master (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (p q : ℕ → K) :
    diff p (diff p (J U V q))-diff q (diff p (J U V p)) =
      comm (diff p (J U V p)) (J U V q)+comm (J U V p) (diff p (J U V q)) := by
  have h := congrArg (diff p) (right_maurer U V hUV hVU p q)
  rw [diff_sub,diff_commutator,diff_comm p q (J U V p)] at h
  exact h

/-- One diagonal term of the scalar BG master. In particular the root
residual survives even when the root mass vanishes. -/
theorem scalar_master (U V : Series K) (hUV : U*V=1) (hVU : V*U=1)
    (mark p : ℕ → K) :
    diff p (diff p (omega U V mark))-comm (J U V p) (diff p (omega U V mark)) =
      diff mark (diff p (J U V p))+comm (diff p (J U V p)) (omega U V mark) := by
  have h := congrArg (diff p) (marked_maurer U V hUV hVU mark p)
  rw [diff_sub,diff_commutator,diff_comm p mark (J U V p)] at h
  rw [h]
  abel

end YMEYM.PureYMDR20261018.Maurer
