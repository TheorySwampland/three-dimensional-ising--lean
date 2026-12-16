module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.OrderedTests

/-! Positivity of one separated two-point value follows from signs of
smeared fourth moments and cumulants. No covariance of the law is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {K : CorrelationKernel}

/-- For a nonnegative fourth moment and a negative fourth cumulant at
(f,f,f,g), the covariance of the centered variables is strictly positive. -/
theorem pair_pos_of_fourth_sign (hκ : HasNegativeFourthCumulants μ)
    (f g : RealTest) (hf : f ≠ 0 ∧ ∀ x, 0 ≤ f x) (hg : g ≠ 0 ∧ ∀ x, 0 ≤ g x)
    (h₄ : 0 ≤ mixedMoment μ ![f, f, f, g]) :
    0 < ∫ ω : TemperedField, ω f * ω g ∂μ.toMeasure := by
  have hsign := hκ ![f, f, f, g] (by
    intro i
    fin_cases i <;> first | exact hf | exact hg)
  have hp := h₄.trans_lt (sub_neg.mp hsign)
  have hpos : 0 ≤ ∫ ω : TemperedField, ω f * ω f ∂μ.toMeasure :=
    integral_nonneg fun _ => mul_self_nonneg _
  by_contra! hn
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hpos hn
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hn hpos
  exact hp.not_ge (add_nonpos (add_nonpos h₁ h₁) h₂)

/-- A positive pairing of nonnegative compact test functions with disjoint
closed supports detects a positive value of any representing kernel away
from the diagonal. -/
theorem exists_positive_two_point_in_supports (hK : RepresentsSeparatedMoments μ K)
    (f g : RealTest) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hc : HasCompactSupport (f : Point 2 → ℝ)) (hd : HasCompactSupport (g : Point 2 → ℝ))
    (hs : Disjoint (tsupport (f : Point 2 → ℝ)) (tsupport (g : Point 2 → ℝ)))
    (hp : 0 < ∫ ω : TemperedField, ω f * ω g ∂μ.toMeasure) :
    ∃ x ∈ tsupport (f : Point 2 → ℝ), ∃ y ∈ tsupport (g : Point 2 → ℝ),
      x ≠ y ∧ 0 < K 2 ![x, y] := by
  obtain ⟨M, hm, hk⟩ := hK
  obtain ⟨_, t, ht, he⟩ := hm 2 ![f, g]
  let B := {x : Config 2 2 | ∀ i, x i ∈ tsupport (![f, g] i : Point 2 → ℝ)}
  have hb : IsCompact B := isCompact_pi_infinite (fun i => by
    fin_cases i
    · exact hc
    · exact hd)
  have hsub : tsupport (t : Config 2 2 → ℂ) ⊆ B := by
    refine closure_minimal ?_ hb.isClosed
    intro x hx i
    rw [Function.mem_support, ht, Complex.ofReal_ne_zero] at hx
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i))
  have hsep (x : Config 2 2) (hx : x ∈ tsupport (t : Config 2 2 → ℂ)) : x 0 ≠ x 1 := by
    have h₀ : x 0 ∈ tsupport (f : Point 2 → ℝ) := hsub hx 0
    have h₁ : x 1 ∈ tsupport (g : Point 2 → ℝ) := hsub hx 1
    exact fun e => Set.disjoint_left.mp hs h₀ (e.symm ▸ h₁)
  have hdis : Disjoint (tsupport (t : Config 2 2 → ℂ)) (coincidenceLocus 2 2) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨i, j, hij, h⟩
    have hne := hsep x hx
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact hne h | exact hne h.symm
  obtain ⟨hi, hv⟩ := (hk 2).2 t (hb.of_isClosed_subset (isClosed_tsupport _) hsub) hdis
  have hpos : 0 < (M 2 t).re := by
    rw [he, Complex.ofReal_re]
    simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using hp
  rw [hv] at hpos
  change 0 < RCLike.re (∫ x, (K 2 x : ℂ) * t x) at hpos
  rw [← integral_re hi] at hpos
  by_contra! hneg
  apply hpos.not_ge
  apply integral_nonpos
  intro x
  by_cases hx : t x = 0
  · simp [hx]
  have hx' : x ∈ tsupport (t : Config 2 2 → ℂ) := subset_tsupport _ hx
  have hp' := hneg _ (hsub hx' 0) _ (hsub hx' 1) (hsep x hx')
  have hpair : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
  rw [hpair] at hp'
  change ((K 2 x : ℂ) * t x).re ≤ 0
  rw [ht, ← Complex.ofReal_mul, Complex.ofReal_re, Fin.prod_univ_two]
  exact mul_nonpos_of_nonpos_of_nonneg hp' (mul_nonneg (hf _) (hg _))

/-- In particular the two-point kernel has a positive off-diagonal value. -/
theorem exists_positive_two_point_of_pair (hK : RepresentsSeparatedMoments μ K)
    (f g : RealTest) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hc : HasCompactSupport (f : Point 2 → ℝ)) (hd : HasCompactSupport (g : Point 2 → ℝ))
    (hs : Disjoint (tsupport (f : Point 2 → ℝ)) (tsupport (g : Point 2 → ℝ)))
    (hp : 0 < ∫ ω : TemperedField, ω f * ω g ∂μ.toMeasure) :
    ∃ x y : Point 2, x ≠ y ∧ 0 < K 2 ![x, y] := by
  obtain ⟨x, _, y, _, hxy, hpos⟩ :=
    exists_positive_two_point_in_supports hK f g hf hg hc hd hs hp
  exact ⟨x, y, hxy, hpos⟩

/-- Two disjoint time windows turn the smeared fourth-order signs into
strict positivity somewhere off the diagonal. -/
theorem exists_positive_two_point_of_fourth_sign (hK : RepresentsSeparatedMoments μ K)
    (hκ : HasNegativeFourthCumulants μ)
    (h₄ : ∀ f : Fin 4 → RealTest, (∀ i x, 0 ≤ f i x) → 0 ≤ mixedMoment μ f) :
    ∃ x y : Point 2, x ≠ y ∧ 0 < K 2 ![x, y] := by
  obtain ⟨f, hf, hc, _, ho⟩ := IsingI.exists_ordered_tests
  have hs : Disjoint (tsupport (f 0 : Point 2 → ℝ)) (tsupport (f 1 : Point 2 → ℝ)) :=
    Set.disjoint_left.mpr fun x hx hy => (lt_irrefl _) (ho 0 1 (by decide) x x hx hy)
  refine exists_positive_two_point_of_pair hK (f 0) (f 1) (hf 0).2 (hf 1).2 (hc 0) (hc 1) hs ?_
  apply pair_pos_of_fourth_sign hκ _ _ (hf 0) (hf 1)
  apply h₄
  intro i x
  fin_cases i <;> first | exact (hf 0).2 x | exact (hf 1).2 x

end UniqueCFT
end
