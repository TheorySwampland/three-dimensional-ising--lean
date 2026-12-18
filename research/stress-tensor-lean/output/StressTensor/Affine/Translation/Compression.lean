module

public import StressTensor.Affine.Translation.Test

/-! A finite-sample compression theorem. The error uses a second moment
of the score under the actual masked input. No estimate on the score in
high-dimensional pure noise is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture

variable {Ω E B F : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) {p : Ω → ℝ}
    {S U V : Ω → E} {g : Ω → ℝ} {ε η δ t A J M d : ℝ}

def row (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (p : Ω → ℝ) (S V U : Ω → E)
    (g : Ω → ℝ) (y : B) :=
  ∫ w, sectionValue L p U (fun x => Local.score p S V x * mean p U g x) (y,w)
    ∂stdGaussian F

theorem score_input (p : Ω → ℝ) (S V U : Ω → E)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    MemLp (Local.score p S V) 2 (Local.reportLaw p U) :=
  Local.memLp_report p U hp h1 _ (Local.continuous_score _ _ _ hp h1).measurable
    (fun i => Local.score_shift_memLp p S V hp h1 (U i))

theorem test_row_bound (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (he : 0 < ε) (hη : 0 < η) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t)
    (hS : Input p (exterior L S) (interiorSignal L S) t A J)
    (hU : Input p (exterior L U) (interiorSignal L U) t A J)
    {g : B → Ω → ℝ} (hm : ∀ i, Measurable (fun y => g y i)) (hg : ∀ y i, |g y i| ≤ 1)
    (hs : (∫ x, Local.score p S V x ^ 2 ∂Local.reportLaw p U) ≤ M)
    (hl : IntegralBound (Local.reportLaw p (exterior L U))
      (fun y => |Local.score p (exterior L S) (exterior L V) y|) d) :
    IntegralBound (Local.reportLaw p (exterior L U)) (fun y => |row L p S V U (g y) y|)
      (d + ε*M + ε⁻¹*chiCost η (excessCost δ t A J) (excessCost δ t A J)) := by
  let hμ := Local.probability_report p (exterior L U) hp h1
  have hχ := chi_average hη (hU.excess_bound hp h1 hU hd hd' ht)
    (hS.excess_bound hp h1 hU hd hd' ht)
  have hi := score_input p S V U hp h1
  obtain ⟨hQ, hQ', hQ''⟩ := row_disintegrate L hp h1 hi.integrable_sq
  obtain ⟨hZ,hZ',_⟩ := row_disintegrate L hp h1
    (hi.integrable_mul (testMean_memLp L hp h1 U hm hg))
  have hR := (hl.add ((show IntegralBound _ _ M from ⟨hQ', hQ''.symm.trans_le hs⟩).scale he.le)).add
    (hχ.scale (inv_nonneg.mpr he.le))
  have hrow (y : B) : row L p S V U (g y) y =
      ∫ w, sectionValue L p U (Local.score p S V * testMean L p U g) (y,w) ∂stdGaussian F := by
    simp only [row, sectionValue, Pi.mul_apply, testMean_join]
  simp only [hrow]
  refine ⟨hZ'.abs, (integral_mono_ae hZ'.abs hR.integrable ?_).trans hR.le⟩
  filter_upwards [hQ,hZ] with y hy hz
  let a := fun w => Local.score p S V (join L y w)
  let z := posterior p (exterior L U) y
  let q := posterior p (exterior L S) y
  have hu (w : F) : sectionValue L p U (Local.score p S V * testMean L p U g) (y,w) =
      density (z*g y) (interiorSignal L U) w * a w := by
    rw [sectionValue, Pi.mul_apply, testMean_join, mul_comm (Local.score _ _ _ _), ← mul_assoc]
    exact congrArg (· * a w) (signed_factor L hp h1 U (g y) y w)
  have hw : Integrable (fun w => density (z*g y) (interiorSignal L U) w * a w)
      (stdGaussian F) := by simpa only [hu] using hz
  obtain ⟨hmodel, hscore⟩ := score_projected L hp h1 S V y
  have h := high_shift he hη (posterior_nonneg p _ hp h1 y) (sum_posterior p _ hp h1 y)
    (posterior_nonneg p _ hp h1 y) (sum_posterior p _ hp h1 y) (hg y) hw hmodel hy
  rw [hscore] at h
  simp only [hu]
  exact h

theorem test_bound (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (he : 0 < ε) (hη : 0 < η) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t)
    (hS : Input p (exterior L S) (interiorSignal L S) t A J)
    (hU : Input p (exterior L U) (interiorSignal L U) t A J)
    (hs : (∫ x, Local.score p S V x ^ 2 ∂Local.reportLaw p U) ≤ M)
    (hl : IntegralBound (Local.reportLaw p (exterior L U))
      (fun y => |Local.score p (exterior L S) (exterior L V) y|) d) :
    TestBound L p S V U
      (d + ε*M + ε⁻¹*chiCost η (excessCost δ t A J) (excessCost δ t A J)) := by
  intro g hm hg
  have hi : Integrable (Local.score p S V * testMean L p U g) (Local.reportLaw p U) :=
    (score_input p S V U hp h1).integrable_mul (testMean_memLp L hp h1 U hm hg)
  rw [testReading_eq L hp h1 U hm hg S V]
  change |∫ x, (Local.score p S V * testMean L p U g) x ∂Local.reportLaw p U| ≤ _
  rw [(row_disintegrate L hp h1 hi).2.2]
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [row, sectionValue, Pi.mul_apply, testMean_join] using
    (test_row_bound L hp h1 he hη hd hd' ht hS hU hm hg hs hl).le

theorem row_bound (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (he : 0 < ε) (hη : 0 < η) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t)
    (hS : Input p (exterior L S) (interiorSignal L S) t A J)
    (hU : Input p (exterior L U) (interiorSignal L U) t A J)
    (hg : ∀ i, |g i| ≤ 1)
    (hs : (∫ x, Local.score p S V x ^ 2 ∂Local.reportLaw p U) ≤ M)
    (hl : IntegralBound (Local.reportLaw p (exterior L U))
      (fun y => |Local.score p (exterior L S) (exterior L V) y|) d) :
    IntegralBound (Local.reportLaw p (exterior L U)) (fun y => |row L p S V U g y|)
      (d + ε*M + ε⁻¹*chiCost η (excessCost δ t A J) (excessCost δ t A J)) := by
  exact test_row_bound L hp h1 he hη hd hd' ht hS hU
    (g := fun _ => g) (fun _ => measurable_const) (fun _ => hg) hs hl

theorem compression (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (he : 0 < ε) (hη : 0 < η) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t)
    (hS : Input p (exterior L S) (interiorSignal L S) t A J)
    (hU : Input p (exterior L U) (interiorSignal L U) t A J)
    (hg : ∀ i, |g i| ≤ 1)
    (hs : (∫ x, Local.score p S V x ^ 2 ∂Local.reportLaw p U) ≤ M)
    (hl : IntegralBound (Local.reportLaw p (exterior L U))
      (fun y => |Local.score p (exterior L S) (exterior L V) y|) d) :
    |reading p S V U g| ≤ d + ε*M +
      ε⁻¹*chiCost η (excessCost δ t A J) (excessCost δ t A J) := by
  have hi : Integrable (fun x => Local.score p S V x * mean p U g x) (Local.reportLaw p U) :=
    (score_input p S V U hp h1).integrable_mul (Local.mean_memLp p U g hp h1)
  rw [reading_eq hp h1, (row_disintegrate L hp h1 hi).2.2]
  exact abs_integral_le_integral_abs.trans
    (row_bound L hp h1 he hη hd hd' ht hS hU hg hs hl).le

end StressTensor.Affine.Translation
end

