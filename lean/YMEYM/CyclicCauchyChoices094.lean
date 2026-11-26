import YMEYM.CyclicK4Semantic

/-! Ordered choices of a finite K-word partition for each of four
consecutive source words. These lemmas preserve positional multiplicity. -/
set_option autoImplicit false
namespace YMEYM.CyclicCauchyChoices094

noncomputable section
open CayleyTrees ChiralAction CyclicK4Direct

variable {α β K : Type*} [CommSemiring K]

/-- All ordered choices, one from each of a list of finite choice lists. -/
def choices (f : α → List β) : List α → List (List β)
  | [] => [[]]
  | a :: as => (f a).flatMap fun b => (choices f as).map (b :: ·)

theorem choices_nil (f : α → List β) : choices f [] = [[]] := rfl

theorem choices_cons (f : α → List β) (a : α) (as : List α) :
    choices f (a :: as) = (f a).flatMap fun b => (choices f as).map (b :: ·) := rfl

theorem mem_choices_iff (f : α → List β) (q : List α) (ps : List β) :
    ps ∈ choices f q ↔ List.Forall₂ (fun a b => b ∈ f a) q ps := by
  induction q generalizing ps with
  | nil => simp [choices, List.forall₂_nil_left_iff]
  | cons a as ih =>
      cases ps with
      | nil => simp [choices]
      | cons b bs => simp [choices_cons, List.mem_flatMap, ih]

theorem nodup_choices (f : α → List β) (hf : ∀ a, (f a).Nodup)
    (q : List α) : (choices f q).Nodup := by
  induction q with
  | nil => simp [choices]
  | cons a as ih =>
      rw [choices_cons, List.nodup_flatMap]
      refine ⟨fun b _ => ih.map (fun x y h => (List.cons.inj h).2), ?_⟩
      refine (hf a).pairwise_of_forall_ne fun b _ b' _ hne => ?_
      intro ps hps hps'
      rcases List.mem_map.mp hps with ⟨xs, _, rfl⟩
      rcases List.mem_map.mp hps' with ⟨ys, _, heq⟩
      exact hne (List.cons.inj heq.symm).1

theorem sum_flatMap (xs : List α) (f : α → List K) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The Cauchy expansion of a product of finite sums is the sum over
ordered choices. This is a list theorem, so equal-valued choices keep their
positional multiplicity. -/
theorem sum_choices_prod (f : α → List β) (g : β → K) (q : List α) :
    ((choices f q).map fun ps => (ps.map g).prod).sum =
      (q.map fun a => ((f a).map g).sum).prod := by
  induction q with
  | nil => simp [choices]
  | cons a as ih =>
      simp only [choices_cons, List.map_flatMap,
        List.map_map, List.prod_cons, List.map_cons, List.prod_cons]
      rw [sum_flatMap]
      simp only [List.map_cons, List.prod_cons, Function.comp_def,
        List.sum_map_mul_left, ih, List.sum_map_mul_right]

end
end YMEYM.CyclicCauchyChoices094
