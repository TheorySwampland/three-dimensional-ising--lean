module

public import IsingI.Definition
public import IsingI.Units
public import QFTModel.Ising3D.StatisticalMechanics.Definition
import NonzeroQFT.Magnetization
import NonGaussianQFT.GaussianMoment

/-! Passing the finite-spacing cumulant gap to the same weak limit.
The field factor is arbitrary. Its product with each test's standard
deviation has a positive limit along the entire prescribed sequence. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.StatisticalMechanics
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh
  fourth_moment_eq_of_gaussianLaw)

namespace Window

variable {ν : CriticalState} {a : ℕ → ℝ} {z : ℝ → NormalizationFactor} {μ : FieldLaw}

private theorem pair_tendsto (hm : IsFieldLimit ν atTop a z μ) (f g : RealTest) :
    Tendsto (fun j => ∫ ω : TemperedField, ω f * ω g
      ∂(rescaledFieldLaw ν (a j) (z (a j))).toMeasure)
      atTop (𝓝 (∫ ω : TemperedField, ω f * ω g ∂μ.toMeasure)) := by
  simpa [mixedMoment, Fin.prod_univ_two] using (hm.2 2 ![f, g]).2.2

theorem cumulant_tendsto (hm : IsFieldLimit ν atTop a z μ) (f : Fin 4 → RealTest) :
    Tendsto (fun j => centeredFourthCumulant (rescaledFieldLaw ν (a j) (z (a j))).toMeasure
      (fun i ω => ω (f i))) atTop
      (𝓝 (centeredFourthCumulant μ.toMeasure (fun i ω => ω (f i)))) := by
  have h (i j : Fin 4) := pair_tendsto hm (f i) (f j)
  exact (hm.2 4 f).2.2.sub ((((h 0 1).mul (h 2 3)).add
    ((h 0 2).mul (h 1 3))).add ((h 0 3).mul (h 1 2)))

private theorem rescaled_moment (ν : CriticalState) (u : NormalizationFactor)
    {s : ℝ} (hs : 0 < s) {n : ℕ} (f : Fin n → RealTest) :
    mixedMoment (rescaledFieldLaw ν s u) f =
      (u : ℝ) ^ n * ∫ σ, ∏ i, rawMagnetization s σ (f i) ∂ν.val.toMeasure := by
  have hm : Measurable (fun σ => (u : ℝ) • rawMagnetization s σ) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh hs).2
  have hc : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ (fun i _ => continuous_eval_const (f i))
  rw [mixedMoment, rescaledFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Fin.prod_const, integral_const_mul]

theorem rescaled_cumulant (ν : CriticalState) (u : NormalizationFactor)
    {s : ℝ} (hs : 0 < s) (f : Fin 4 → NormalizationTest) :
    centeredFourthCumulant (rescaledFieldLaw ν s u).toMeasure (fun i ω => ω (f i).test) =
      (u : ℝ) ^ 4 * magnetizationFourthCumulant ν s f := by
  have h₄ := rescaled_moment ν u hs (fun i => (f i).test)
  unfold mixedMoment at h₄
  have h₂ (i j : Fin 4) :
      (∫ ω : TemperedField, ω (f i).test * ω (f j).test ∂(rescaledFieldLaw ν s u).toMeasure) =
      (u : ℝ) ^ 2 *
        ∫ σ, rawMagnetization s σ (f i).test * rawMagnetization s σ (f j).test ∂ν.val.toMeasure := by
    simpa [mixedMoment, Fin.prod_univ_two] using rescaled_moment ν u hs ![(f i).test, (f j).test]
  unfold magnetizationFourthCumulant centeredFourthCumulant wickSum
  simp only [h₄, h₂]
  ring

/-- A lower bound in units of the four standard deviations survives
in those exact units, with the same constant. -/
theorem transfer (ha : IsVanishingMesh a) (hm : IsFieldLimit ν atTop a z μ)
    (hn : IsNonzeroLaw μ) (f : Fin 4 → NormalizationTest) {c : ℝ}
    (hg : ∀ᶠ s in 𝓝[>] (0 : ℝ), c * (∏ i, normalization ν (f i) s) ≤
      -magnetizationFourthCumulant ν s f) :
    c * (∏ i, Real.sqrt (∫ ω : TemperedField, (ω (f i).test) ^ 2 ∂μ.toMeasure)) ≤
      -centeredFourthCumulant μ.toMeasure (fun i ω => ω (f i).test) := by
  have hprod := tendsto_finsetProd Finset.univ
    (fun i _ => (weak_limit_scale ha hm.1 hn (f i)).2)
  have hmesh : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  apply le_of_tendsto_of_tendsto (hprod.const_mul c)
    (cumulant_tendsto hm (fun i => (f i).test)).neg
  filter_upwards [hmesh.eventually hg] with j hj
  rw [Finset.prod_mul_distrib, Fin.prod_const, rescaled_cumulant ν _ (ha.1 j) f,
    ← mul_neg, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left hj (pow_nonneg (z (a j)).property.le 4)

/-- A fixed quartet of nonzero nonnegative tests has a strictly positive
product of limiting standard deviations. -/
theorem negative_of_gap (ha : IsVanishingMesh a) (hm : IsFieldLimit ν atTop a z μ)
    (hn : IsNonzeroLaw μ)
    (hgap : ∀ f : Fin 4 → NormalizationTest, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) s
      0 < Z ∧ c * Z ≤ -magnetizationFourthCumulant ν s f) :
    HasNegativeFourthCumulants μ := by
  intro F hF
  let f : Fin 4 → NormalizationTest := fun i => ⟨F i, (hF i).2, (hF i).1⟩
  obtain ⟨c, hc, hg⟩ := hgap f
  have h := transfer ha hm hn f (c := c) (hg.mono (fun _ hs => hs.2))
  exact neg_pos.mp ((mul_pos hc (Finset.prod_pos fun i _ =>
    (weak_limit_scale ha hm.1 hn (f i)).1)).trans_le h)

end Window

/-- Every individual nonzero nonnegative test excludes every Gaussian
law, including the case of zero variance. -/
theorem non_gaussian_at_test {μ : FieldLaw}
    (hc : ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0)
    (h₄ : HasNegativeFourthCumulants μ) (p : NormalizationTest) (m : ℝ) (v : NNReal) :
    μ.toMeasure.map (fun ω : TemperedField => ω p.test) ≠ gaussianReal m v := by
  intro he
  have hlaw : HasLaw (fun ω : TemperedField => ω p.test) (gaussianReal m v) μ.toMeasure :=
    ⟨(continuous_eval_const p.test).aemeasurable, he⟩
  have h := h₄ (fun _ => p.test) (fun _ => ⟨p.nonzero, p.nonnegative⟩)
  simp only [centeredFourthCumulant, wickSum, Fin.prod_const, ← sq] at h
  linarith only [h, fourth_moment_eq_of_gaussianLaw hlaw (hc p.test)]

end IsingI
end
