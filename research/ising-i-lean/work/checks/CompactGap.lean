module

public import IsingI.UniversalFourth
public import QFTModel.Ising3D.StatisticalMechanics.Definition
import NonzeroQFT.Magnetization

/-! A dimensionless fourth-cumulant gap on every sufficiently fine real mesh.
A sequence on which the gap closes would have a variance-normalized limit
with a vanishing fourth cumulant on the same four tests. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.StatisticalMechanics
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)

namespace Gap

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- A product of two evaluations is a mixed moment. -/
private theorem pair_tendsto (hm : MixedMomentsConverge ν p a μ) (f g : RealTest) :
    Tendsto (fun j => ∫ ω : TemperedField, ω f * ω g ∂(normalizedFieldLaw ν p (a j)).toMeasure)
      atTop (𝓝 (∫ ω : TemperedField, ω f * ω g ∂μ.toMeasure)) := by
  simpa [mixedMoment, Fin.prod_univ_two] using (hm 2 ![f, g]).2.2

theorem cumulant_tendsto (hm : MixedMomentsConverge ν p a μ) (f : Fin 4 → RealTest) :
    Tendsto (fun j => centeredFourthCumulant (normalizedFieldLaw ν p (a j)).toMeasure
      (fun i ω => ω (f i))) atTop
      (𝓝 (centeredFourthCumulant μ.toMeasure (fun i ω => ω (f i)))) := by
  have h (i j : Fin 4) := pair_tendsto hm (f i) (f j)
  exact (hm 4 f).2.2.sub ((((h 0 1).mul (h 2 3)).add
    ((h 0 2).mul (h 1 3))).add ((h 0 3).mul (h 1 2)))

private theorem normalized_moment (ν : CriticalState) (p : NormalizationTest)
    {s : ℝ} (hs : 0 < s) {n : ℕ} (f : Fin n → RealTest) :
    mixedMoment (normalizedFieldLaw ν p s) f =
      (normalization ν p s)⁻¹ ^ n * ∫ σ, ∏ i, rawMagnetization s σ (f i) ∂ν.val.toMeasure := by
  have hm : Measurable (normalizedMagnetization ν p s) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh hs).2
  have hc : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ (fun i _ => continuous_eval_const (f i))
  rw [mixedMoment, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [normalizedMagnetization, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Fin.prod_const, integral_const_mul]

/-- The four powers in the numerator match those in the product of standard deviations. -/
theorem normalized_cumulant (ν : CriticalState) (p : NormalizationTest)
    {s : ℝ} (hs : 0 < s) (f : Fin 4 → NormalizationTest) :
    centeredFourthCumulant (normalizedFieldLaw ν p s).toMeasure (fun i ω => ω (f i).test) =
      magnetizationFourthCumulant ν s f / normalization ν p s ^ 4 := by
  have h₄ := normalized_moment ν p hs (fun i => (f i).test)
  unfold mixedMoment at h₄
  have h₂ (i j : Fin 4) :
      (∫ ω : TemperedField, ω (f i).test * ω (f j).test ∂(normalizedFieldLaw ν p s).toMeasure) =
      (normalization ν p s)⁻¹ ^ 2 *
        ∫ σ, rawMagnetization s σ (f i).test * rawMagnetization s σ (f j).test ∂ν.val.toMeasure := by
    simpa [mixedMoment, Fin.prod_univ_two] using normalized_moment ν p hs ![(f i).test, (f j).test]
  unfold magnetizationFourthCumulant centeredFourthCumulant wickSum
  simp only [h₄, h₂, div_eq_mul_inv, ← inv_pow]
  ring

/-- Along any convergent sequence, an error tending to zero is eventually
strictly below the deficit measured in these four standard deviations. -/
theorem eventual_gap (ht : IsSubsequentialScalingLimit ν p a μ)
    (h₄ : HasNegativeFourthCumulants μ) (f : Fin 4 → NormalizationTest)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ j in atTop, let Z := ∏ i, normalization ν (f i) (a j)
      0 < Z ∧ ε j * Z ≤ -magnetizationFourthCumulant ν (a j) f := by
  have ht' := cumulant_tendsto (mixed_moments_converge ν p a μ ht).1 (fun i => (f i).test)
  have hprod := tendsto_finsetProd Finset.univ (fun i _ => tendsto_normalization_ratio ht (f i))
  have hneg := h₄ (fun i => (f i).test) (fun i => ⟨(f i).nonzero, (f i).nonnegative⟩)
  have hcomp := (hε.mul hprod).eventually_lt ht'.neg (by rw [zero_mul]; exact neg_pos.mpr hneg)
  have hpos : ∀ᶠ j in atTop, ∀ i, 0 < normalization ν (f i) (a j) :=
    eventually_all.mpr fun i => eventually_normalization_pos ν (f i) ht.1
  filter_upwards [hcomp, hpos, eventually_normalization_pos ν p ht.1] with j hj hZj hp
  refine ⟨Finset.prod_pos fun i _ => hZj i, ?_⟩
  rw [Finset.prod_div_distrib, Fin.prod_const, normalized_cumulant ν p (ht.1.1 j) f,
    ← neg_div, ← mul_div_assoc] at hj
  exact ((div_lt_div_iff_of_pos_right (pow_pos hp 4)).mp hj).le

end Gap

/-- A fixed quartet of nonzero, nonnegative tests exhibits a strict common
gap on every sufficiently small positive mesh. -/
theorem gap_via_subsequence (ν : CriticalState) (hb : UniformBubble ν)
    (f : Fin 4 → NormalizationTest) :
    ∃ c > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) a
      0 < Z ∧ c * Z ≤ -magnetizationFourthCumulant ν a f := by
  let P (c a : ℝ) := (0 < ∏ i, normalization ν (f i) a) ∧
    c * (∏ i, normalization ν (f i) a) ≤ -magnetizationFourthCumulant ν a f
  change ∃ c > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), P c a
  by_contra hfail
  obtain ⟨ε, _, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hbad (n : ℕ) : ∃ s, ¬ P (ε n) s ∧ 0 < s ∧ s < ε n := by
    have hfr : ∃ᶠ s in 𝓝[>] (0 : ℝ), ¬ P (ε n) s :=
      not_eventually.mp (fun h => hfail ⟨_, hε n, h⟩)
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    exact (hfr.and_eventually (hpos.and ((eventually_lt_nhds (hε n)).filter_mono
      nhdsWithin_le_nhds))).exists
  choose a ha using hbad
  have hm : IsVanishingMesh a :=
    ⟨fun j => (ha j).2.1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hε' (fun j => (ha j).2.1.le) (fun j => (ha j).2.2.le)⟩
  obtain ⟨k, μ, hk, ht⟩ := exists_weakly_convergent_subsequence ν selectionTest a hm
  obtain ⟨η, c, hc, ht', heq⟩ := normalized_to_selection ht
  obtain ⟨h₄, _⟩ := fourth_of_selection hb ht' hc heq
  obtain ⟨j, hj⟩ := (Gap.eventual_gap ht h₄ f (hε'.comp hk.tendsto_atTop)).exists
  exact (ha (k j)).1 hj

end IsingI
end
