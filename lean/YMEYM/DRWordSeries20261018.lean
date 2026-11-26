import YMEYM.CayleyRowIdentity

/-! Unital noncommutative formal word series.  Every coefficient product is
a finite deconcatenation sum, including both empty cuts. The derivative and
marked-letter derivative use actual word weights and satisfy Leibniz. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace YMEYM.PureYMDR20261018.WordSeries

abbrev Word := List ℕ
variable {K : Type*} [CommRing K]

def conv (f g : Word → K) : Word → K
  | [] => f [] * g []
  | a :: w => f [] * g (a :: w) + conv (fun v => f (a :: v)) g w

theorem conv_nil (f g : Word → K) : conv f g [] = f [] * g [] := rfl
theorem conv_cons (f g : Word → K) (a : ℕ) (w : Word) :
    conv f g (a :: w) = f [] * g (a :: w) + conv (fun v => f (a :: v)) g w := rfl

theorem conv_add_left (f g h : Word → K) (w : Word) :
    conv (f + g) h w = conv f h w + conv g h w := by
  induction w generalizing f g with
  | nil => simp [conv, add_mul]
  | cons a w ih =>
    have hh := ih (fun v => f (a :: v)) (fun v => g (a :: v))
    change conv (fun v => f (a :: v) + g (a :: v)) h w = _ at hh
    simp only [conv, Pi.add_apply, add_mul]
    rw [hh]
    ring

theorem conv_add_right (f g h : Word → K) (w : Word) :
    conv f (g + h) w = conv f g w + conv f h w := by
  induction w generalizing f with
  | nil => simp [conv, mul_add]
  | cons a w ih => simp only [conv, Pi.add_apply, mul_add, ih]; ring

theorem conv_scale_left (c : K) (f g : Word → K) (w : Word) :
    conv (fun v => c * f v) g w = c * conv f g w := by
  induction w generalizing f with
  | nil => simp [conv, mul_assoc]
  | cons a w ih => simp only [conv, ih]; ring

theorem conv_scale_right (c : K) (f g : Word → K) (w : Word) :
    conv f (fun v => c * g v) w = c * conv f g w := by
  induction w generalizing f with
  | nil => simp [conv]; ring
  | cons a w ih => simp only [conv, ih]; ring

theorem conv_assoc (f g h : Word → K) (w : Word) :
    conv (conv f g) h w = conv f (conv g h) w := by
  induction w generalizing f g h with
  | nil => simp [conv, mul_assoc]
  | cons a w ih =>
    rw [conv_cons, conv_nil, conv_cons]
    have hs : (fun v => conv f g (a :: v)) =
        (fun v => f [] * g (a :: v)) + conv (fun v => f (a :: v)) g := rfl
    rw [hs, conv_add_left, conv_scale_left, ih, conv_cons]
    ring

def unit : Word → K := fun w => if w = [] then 1 else 0

theorem conv_zero_left (f : Word → K) (w : Word) : conv 0 f w = 0 := by
  induction w with
  | nil => simp [conv]
  | cons a w ih =>
    change 0 * f (a :: w) + conv 0 f w = 0
    rw [zero_mul, zero_add, ih]

theorem conv_zero_right (f : Word → K) (w : Word) : conv f 0 w = 0 := by
  induction w generalizing f with
  | nil => simp [conv]
  | cons a w ih => simp [conv, ih]

theorem conv_unit_left (f : Word → K) (w : Word) : conv unit f w = f w := by
  cases w with
  | nil => simp [conv, unit]
  | cons a w =>
    change (1 : K) * f (a :: w) + conv 0 f w = f (a :: w)
    rw [conv_zero_left, add_zero, one_mul]

theorem conv_unit_right (f : Word → K) (w : Word) : conv f unit w = f w := by
  induction w generalizing f with
  | nil => simp [conv, unit]
  | cons a w ih => simp [conv, unit, ih]

@[ext] structure Series (K : Type*) where
  coeff : Word → K

instance : Zero (Series K) := ⟨⟨0⟩⟩
instance : Add (Series K) := ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩
instance : Neg (Series K) := ⟨fun f => ⟨-f.coeff⟩⟩
instance : Sub (Series K) := ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩
instance : SMul ℕ (Series K) := ⟨fun n f => ⟨n • f.coeff⟩⟩
instance : SMul ℤ (Series K) := ⟨fun n f => ⟨n • f.coeff⟩⟩
instance : One (Series K) := ⟨⟨unit⟩⟩
instance : Mul (Series K) := ⟨fun f g => ⟨conv f.coeff g.coeff⟩⟩

theorem coeff_injective : Function.Injective (Series.coeff (K := K)) := by
  intro f g h; cases f; cases g; cases h; rfl

instance : AddCommGroup (Series K) :=
  Function.Injective.addCommGroup Series.coeff coeff_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : NatCast (Series K) := ⟨fun n => ⟨fun w => if w = [] then n else 0⟩⟩
instance : IntCast (Series K) := ⟨fun n => ⟨fun w => if w = [] then n else 0⟩⟩

instance : AddCommGroupWithOne (Series K) where
  natCast_zero := by
    ext w
    change (if w=[] then ((0 : ℕ) : K) else 0)=0
    simp
  natCast_succ n := by
    ext w
    change (if w=[] then ((n+1 : ℕ) : K) else 0)=
      (if w=[] then (n : K) else 0)+unit w
    by_cases h : w=[] <;> simp [unit,h]
  intCast_ofNat n := by
    ext w
    change (if w=[] then (((n : ℕ) : ℤ) : K) else 0)=
      (if w=[] then (n : K) else 0)
    simp
  intCast_negSucc n := by
    ext w
    change (if w=[] then ((Int.negSucc n : ℤ) : K) else 0)=
      -(if w=[] then ((n+1 : ℕ) : K) else 0)
    by_cases h : w=[] <;> simp [h]

instance : Ring (Series K) where
  __ := (inferInstance : AddCommGroupWithOne (Series K))
  mul_assoc f g h := by ext w; exact conv_assoc _ _ _ _
  one_mul f := by ext w; exact conv_unit_left _ _
  mul_one f := by ext w; exact conv_unit_right _ _
  left_distrib f g h := by ext w; exact conv_add_right _ _ _ _
  right_distrib f g h := by ext w; exact conv_add_left _ _ _ _
  zero_mul f := by ext w; exact conv_zero_left _ _
  mul_zero f := by ext w; exact conv_zero_right _ _

theorem coeff_mul (f g : Series K) (w : Word) :
    (f*g).coeff w = conv f.coeff g.coeff w := rfl
@[simp] theorem coeff_zero (w : Word) : (0 : Series K).coeff w = 0 := rfl
@[simp] theorem coeff_one (w : Word) : (1 : Series K).coeff w = unit w := rfl
@[simp] theorem coeff_add (f g : Series K) (w : Word) :
    (f+g).coeff w = f.coeff w + g.coeff w := rfl
@[simp] theorem coeff_neg (f : Series K) (w : Word) : (-f).coeff w = -f.coeff w := rfl
@[simp] theorem coeff_sub (f g : Series K) (w : Word) :
    (f-g).coeff w = f.coeff w - g.coeff w := rfl

theorem conv_eq_cuts (f g : Word → K) (w : Word) :
    conv f g w = ((CayleyRowIdentity.cuts w).map fun ab => f ab.1 * g ab.2).sum := by
  induction w generalizing f with
  | nil => simp [conv, CayleyRowIdentity.cuts]
  | cons a w ih => simp [conv, CayleyRowIdentity.cuts, ih, List.map_map, Function.comp_def]

theorem conv_reverse (f g : Word → K) (w : Word) :
    conv f g w.reverse = conv (fun v => g v.reverse) (fun v => f v.reverse) w := by
  rw [conv_eq_cuts,conv_eq_cuts,CayleyRowIdentity.sum_cuts_reverse]
  apply congrArg List.sum
  apply List.map_congr_left
  intros
  exact mul_comm _ _

def weight (q : ℕ → K) (w : Word) : K := (w.map q).sum

theorem weight_append (q : ℕ → K) (a b : Word) :
    weight q (a++b) = weight q a + weight q b := by simp [weight]

def diff (q : ℕ → K) (f : Series K) : Series K := ⟨fun w => weight q w * f.coeff w⟩

@[simp] theorem coeff_diff (q : ℕ → K) (f : Series K) (w : Word) :
    (diff q f).coeff w=weight q w*f.coeff w := rfl

theorem diff_add (q : ℕ → K) (f g : Series K) : diff q (f+g)=diff q f+diff q g := by
  ext w; simp [diff, mul_add]

theorem diff_sub (q : ℕ → K) (f g : Series K) : diff q (f-g)=diff q f-diff q g := by
  ext w; simp [diff, mul_sub]

theorem diff_neg (q : ℕ → K) (f : Series K) : diff q (-f) = -diff q f := by
  ext w; simp [diff]

@[simp] theorem diff_zero (q : ℕ → K) : diff q (0 : Series K)=0 := by
  ext w; simp [diff]

theorem diff_mul (q : ℕ → K) (f g : Series K) :
    diff q (f*g) = diff q f*g + f*diff q g := by
  ext w
  change weight q w * conv f.coeff g.coeff w =
    conv (fun v => weight q v * f.coeff v) g.coeff w +
      conv f.coeff (fun v => weight q v * g.coeff v) w
  rw [conv_eq_cuts, conv_eq_cuts, conv_eq_cuts, ← List.sum_map_mul_left, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ab hab
  rw [← CayleyRowIdentity.mem_cuts.mp hab, weight_append]
  ring

@[simp] theorem diff_one (q : ℕ → K) : diff q (1 : Series K)=0 := by
  ext w
  change weight q w * unit w=0
  by_cases h : w=[]
  · simp [h,weight]
  · simp [unit,h]

theorem diff_comm (p q : ℕ → K) (f : Series K) : diff p (diff q f)=diff q (diff p f) := by
  ext w; change weight p w*(weight q w*f.coeff w)=weight q w*(weight p w*f.coeff w); ring

end YMEYM.PureYMDR20261018.WordSeries
