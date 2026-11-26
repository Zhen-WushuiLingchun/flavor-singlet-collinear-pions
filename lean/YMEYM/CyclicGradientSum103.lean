import YMEYM.CyclicAnchorWeight103

/-! Reindex the literal two-cut/three-factor Cauchy sum by the five
positional lengths of an anchor-last cyclic mark. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace YMEYM.CyclicGradient103

noncomputable section

variable {α K : Type*} [CommSemiring K]

abbrev AnchorSigma := Σ _p : ℕ, Σ _q : ℕ, TripleLengths

def anchorSigma (S : List α) : Finset AnchorSigma :=
  (Finset.range (S.length+1)).sigma fun p =>
    (Finset.range (S.length-p+1)).sigma fun q =>
      lengths3 (S.length-p-q)

def sigmaToLength (x : AnchorSigma) : AnchorLengths :=
  (x.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2,x.2.1)

def lengthToSigma (k : AnchorLengths) : AnchorSigma :=
  ⟨k.1,⟨k.2.2.2.2,(k.2.1,k.2.2.1,k.2.2.2.1)⟩⟩

theorem mem_anchorSigma_iff (S : List α) (p q b c d : ℕ) :
    (⟨p,⟨q,(b,c,d)⟩⟩ : AnchorSigma) ∈ anchorSigma S ↔
      0<b ∧ 0<c ∧ 0<d ∧ p+b+c+d+q=S.length := by
  simp only [anchorSigma,Finset.mem_sigma,Finset.mem_range,
    mem_lengths3_iff]
  constructor
  · rintro ⟨hp,hq,hb,hc,hd,hs⟩
    exact ⟨hb,hc,hd,by omega⟩
  · rintro ⟨hb,hc,hd,hs⟩
    exact ⟨by omega,by omega,hb,hc,hd,by omega⟩

theorem sigmaToLength_mem (S : List α) {x : AnchorSigma}
    (hx : x ∈ anchorSigma S) :
    sigmaToLength x ∈ anchorLengths (S.length+1) := by
  obtain ⟨p,⟨q,⟨b,c,d⟩⟩⟩ := x
  obtain ⟨hb,hc,hd,hs⟩ := (mem_anchorSigma_iff S p q b c d).mp hx
  change (p,b,c,d,q) ∈ anchorLengths (S.length+1)
  rw [mem_anchorLengths_iff]
  exact ⟨hb,hc,hd,by omega⟩

theorem lengthToSigma_mem (S : List α) {k : AnchorLengths}
    (hk : k ∈ anchorLengths (S.length+1)) :
    lengthToSigma k ∈ anchorSigma S := by
  obtain ⟨p,b,c,d,q⟩ := k
  obtain ⟨hb,hc,hd,hs⟩ := (mem_anchorLengths_iff _ _ _ _ _ _).mp hk
  change (⟨p,⟨q,(b,c,d)⟩⟩ : AnchorSigma) ∈ anchorSigma S
  rw [mem_anchorSigma_iff]
  exact ⟨hb,hc,hd,by omega⟩

theorem lengthToSigma_sigmaToLength (x : AnchorSigma) :
    lengthToSigma (sigmaToLength x) = x := by
  obtain ⟨p,⟨q,⟨b,c,d⟩⟩⟩ := x
  rfl

theorem sigmaToLength_lengthToSigma (k : AnchorLengths) :
    sigmaToLength (lengthToSigma k) = k := by
  obtain ⟨p,b,c,d,q⟩ := k
  rfl

theorem sum_anchorSigma_eq_lengths (S : List α)
    {M : Type*} [AddCommMonoid M] (F : AnchorLengths → M) :
    ∑ x ∈ anchorSigma S, F (sigmaToLength x) =
      ∑ k ∈ anchorLengths (S.length+1), F k :=
  Finset.sum_nbij' sigmaToLength lengthToSigma
    (fun _ hx => sigmaToLength_mem S hx)
    (fun _ hk => lengthToSigma_mem S hk)
    (fun x _ => lengthToSigma_sigmaToLength x)
    (fun k _ => sigmaToLength_lengthToSigma k)
    (fun _ _ => rfl)

def sigmaWeight (L : List α → K) (a : α) (S : List α)
    (x : AnchorSigma) : K :=
  L (S.drop (S.length-x.2.1) ++ [a] ++ S.take x.1) *
    tripleWeight L
      ((S.drop x.1).take (S.length-x.1-x.2.1)) x.2.2

theorem sigmaWeight_eq_anchorLengthWeight (L : List α → K)
    (a : α) (S : List α) {x : AnchorSigma}
    (hx : x ∈ anchorSigma S) :
    sigmaWeight L a S x = anchorLengthWeight L a S (sigmaToLength x) := by
  obtain ⟨p,⟨q,⟨b,c,d⟩⟩⟩ := x
  obtain ⟨hb,hc,hd,hs⟩ := (mem_anchorSigma_iff S p q b c d).mp hx
  have hbound : p+q ≤ S.length := by omega
  have hm : S.length-p-q=b+c+d := by omega
  have h1 : segment ((S.drop p).take (S.length-p-q)) 0 b =
      segment S p b := by
    simpa using segment_drop_take S p (S.length-p-q) 0 b (by omega)
  have h2 : segment ((S.drop p).take (S.length-p-q)) b c =
      segment S (p+b) c :=
    segment_drop_take S p (S.length-p-q) b c (by omega)
  have h3 : segment ((S.drop p).take (S.length-p-q)) (b+c) d =
      segment S (p+b+c) d :=
    by simpa [Nat.add_assoc] using
      segment_drop_take S p (S.length-p-q) (b+c) d (by omega)
  simp only [sigmaWeight,anchorLengthWeight,sigmaToLength,
    tripleWeight,threeParts,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,h1,h2,h3]
  ring

theorem anchorGradient_eq_sigma (L : List α → K)
    (a : α) (S : List α) :
    anchorGradient L a S =
      ∑ x ∈ anchorSigma S, sigmaWeight L a S x := by
  change (∑ p ∈ Finset.range (S.length+1),
      ∑ q ∈ Finset.range (S.length-p+1),
        L (S.drop (S.length-q) ++ [a] ++ S.take p) *
          cauchyCoeff 3 L ((S.drop p).take (S.length-p-q))) = _
  simp only [anchorSigma,Finset.sum_sigma]
  simp_rw [cauchyCoeff_three_eq_lengths,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  have hv : ((S.drop p).take (S.length-p-q)).length =
      S.length-p-q := by
    simp only [List.length_take,List.length_drop]
    rw [min_eq_left]
    omega
  rw [hv]
  rfl

theorem anchorGradient_eq_anchorLengthSum (L : List α → K)
    (a : α) (S : List α) :
    anchorGradient L a S =
      ∑ k ∈ anchorLengths (S.length+1), anchorLengthWeight L a S k := by
  rw [anchorGradient_eq_sigma]
  calc
    (∑ x ∈ anchorSigma S, sigmaWeight L a S x) =
        ∑ x ∈ anchorSigma S,
          anchorLengthWeight L a S (sigmaToLength x) := by
            apply Finset.sum_congr rfl
            intro x hx
            exact sigmaWeight_eq_anchorLengthWeight L a S hx
    _ = _ := sum_anchorSigma_eq_lengths S (anchorLengthWeight L a S)

end
end YMEYM.CyclicGradient103
