module

public import NonzeroQFT.SpectralPacketBernstein
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic.Ring

/-! Bernstein sums converge at every nonnegative time for finite combinations of
positive energy transforms. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped NNReal Topology unitInterval

variable {X : Type*}

/-- Integrating the real power of the grid point against the Bernstein weights
uses the time samples at the nonnegative integers. -/
def spectralPacketBernsteinSum (K : ℝ → X → ℂ) (t : ℝ) (N : ℕ) (y : X) : ℂ :=
  ∑ j : Fin (N + 1), (↑((bernstein.z j : ℝ) ^ t) : ℂ) * spectralPacketBernsteinWeight K 1 N j y

private def energyPoint (E : ℝ≥0) : I :=
  ⟨Real.exp (-(E : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr E.2)⟩

private def rpowTest (t : ℝ) (ht : 0 ≤ t) : C(I, ℝ) :=
  ⟨fun x => (x : ℝ) ^ t, (Real.continuous_rpow_const ht).comp continuous_subtypeVal⟩

private theorem integral_energyPoint_rpow (ρ : FiniteMeasure ℝ≥0) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : I, (x : ℝ) ^ t ∂((ρ.map energyPoint : FiniteMeasure I) : Measure I)) =
      ∫ E : ℝ≥0, Real.exp (-t * (E : ℝ)) ∂(ρ : Measure ℝ≥0) := by
  have hm : Measurable energyPoint :=
    (((Real.continuous_exp.comp continuous_subtypeVal.neg).subtype_mk _).measurable)
  change (∫ x : I, rpowTest t ht x ∂((ρ.map energyPoint : FiniteMeasure I) : Measure I)) = _
  rw [FiniteMeasure.toMeasure_map,
    integral_map hm.aemeasurable (rpowTest t ht).continuous.aestronglyMeasurable]
  apply integral_congr_ae (ae_of_all _ fun E => ?_)
  change Real.exp (-(E : ℝ)) ^ t = Real.exp (-t * (E : ℝ))
  rw [← Real.exp_mul]
  congr 1
  ring

private def powerDiffTest (r n : ℕ) : C(I, ℝ) :=
  ⟨fun x => (x : ℝ) ^ n * (1 - (x : ℝ)) ^ r, by fun_prop⟩

private theorem integral_continuous (ρ : FiniteMeasure I) :
    Continuous (fun f : C(I, ℝ) => ∫ x, f x ∂(ρ : Measure I)) := by
  let toL1 := ContinuousMap.toLp (E := ℝ) 1 (ρ : Measure I) ℝ
  have hc := (MeasureTheory.continuous_integral (μ := (ρ : Measure I)) (G := ℝ)).comp toL1.continuous
  refine hc.congr fun f => ?_
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (ρ : Measure I) f)

private theorem integrable_continuousMap (ρ : FiniteMeasure I) (f : C(I, ℝ)) :
    Integrable f (ρ : Measure I) :=
  (ContinuousMap.equivBoundedOfCompact I ℝ f).integrable _

private theorem spectralPacketBernstein_eval_of_laplaceCombination {ι : Type*} [Fintype ι]
    (ρ : ι → FiniteMeasure ℝ≥0) (c : ι → ℂ) {K : ℝ → X → ℂ} {y : X}
    (hK : ∀ t : ℝ, 0 ≤ t → K t y =
      ∑ i, c i * ((∫ E : ℝ≥0, Real.exp (-t * (E : ℝ)) ∂(ρ i).toMeasure : ℝ) : ℂ))
    (N : ℕ) (f : C(I, ℝ)) :
    (∑ j : Fin (N + 1), (f (bernstein.z j) : ℂ) * spectralPacketBernsteinWeight K 1 N j y) =
      ∑ i, c i * ((∫ x, bernsteinApproximation N f x ∂((ρ i).map energyPoint : FiniteMeasure I) : ℝ) : ℂ) := by
  let ν (i : ι) : FiniteMeasure I := (ρ i).map energyPoint
  have hdiff (r n : ℕ) : (packetDiff^[r]) (fun m : ℕ => K m y) n =
      ∑ i, c i * ((∫ x, powerDiffTest r n x ∂(ν i : Measure I) : ℝ) : ℂ) := by
    induction r generalizing n with
    | zero =>
      rw [Function.iterate_zero_apply, hK n (Nat.cast_nonneg n)]
      simp only [← integral_energyPoint_rpow _ _ (Nat.cast_nonneg n), Real.rpow_natCast,
        powerDiffTest, ContinuousMap.coe_mk, pow_zero, mul_one, ν]
    | succ r ih =>
      simp only [Function.iterate_succ_apply', packetDiff, ih, ← Finset.sum_sub_distrib,
        ← mul_sub, ← Complex.ofReal_sub]
      apply Finset.sum_congr rfl
      intro i _
      rw [← integral_sub (integrable_continuousMap (ν i) (powerDiffTest r n))
        (integrable_continuousMap (ν i) (powerDiffTest r (n + 1)))]
      congr 2
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      change (x : ℝ) ^ n * (1 - (x : ℝ)) ^ r - (x : ℝ) ^ (n + 1) * (1 - (x : ℝ)) ^ r =
        (x : ℝ) ^ n * (1 - (x : ℝ)) ^ (r + 1)
      simp only [pow_succ]
      ring
  have hweight (N j : ℕ) : spectralPacketBernsteinWeight K 1 N j y =
      ∑ i, c i * ((∫ x, bernstein N j x ∂(ν i : Measure I) : ℝ) : ℂ) := by
    simp only [spectralPacketBernsteinWeight, mul_one, hdiff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← integral_const_mul]
    congr 2
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [bernstein_apply]
    change (N.choose j : ℝ) * ((x : ℝ) ^ j * (1 - (x : ℝ)) ^ (N - j)) = _
    exact (mul_assoc _ _ _).symm
  simp only [hweight, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_left_comm _ (c i), ← Finset.mul_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 2
  have hint (j : Fin (N + 1)) :=
    (integrable_continuousMap (ν i) (bernstein N j)).const_mul (f (bernstein.z j))
  simp only [bernsteinApproximation.apply, smul_eq_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- At a fixed transverse shift, a finite complex linear combination of positive energy
Laplace transforms is recovered at every nonnegative time by Bernstein sums. -/
theorem tendsto_spectralPacketBernsteinSum_of_laplaceCombination {ι : Type*} [Fintype ι]
    (ρ : ι → FiniteMeasure ℝ≥0) (c : ι → ℂ) {K : ℝ → X → ℂ} {y : X}
    (hK : ∀ t : ℝ, 0 ≤ t → K t y =
      ∑ i, c i * ((∫ E : ℝ≥0, Real.exp (-t * (E : ℝ)) ∂(ρ i).toMeasure : ℝ) : ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => spectralPacketBernsteinSum K t N y) atTop (𝓝 (K t y)) := by
  let ν (i : ι) : FiniteMeasure I := (ρ i).map energyPoint
  let f := rpowTest t ht
  let F (g : C(I, ℝ)) : ℂ := ∑ i, c i * ((∫ x, g x ∂(ν i : Measure I) : ℝ) : ℂ)
  have hF : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (integral_continuous (ν i)))
  have hFvalue : F f = K t y := by
    rw [hK t ht]
    simp only [F, f, rpowTest, ContinuousMap.coe_mk, ν, integral_energyPoint_rpow _ _ ht]
  rw [← hFvalue]
  refine ((hF.tendsto f).comp (bernsteinApproximation_uniform f)).congr' ?_
  exact Eventually.of_forall fun N => (spectralPacketBernstein_eval_of_laplaceCombination ρ c hK N f).symm

/-- For every grid, the total Bernstein weight at a fixed transverse shift is the
zero-time kernel. -/
theorem sum_spectralPacketBernsteinWeight_of_laplaceCombination {ι : Type*} [Fintype ι]
    (ρ : ι → FiniteMeasure ℝ≥0) (c : ι → ℂ) {K : ℝ → X → ℂ} {y : X}
    (hK : ∀ t : ℝ, 0 ≤ t → K t y =
      ∑ i, c i * ((∫ E : ℝ≥0, Real.exp (-t * (E : ℝ)) ∂(ρ i).toMeasure : ℝ) : ℂ))
    (N : ℕ) : (∑ j : Fin (N + 1), spectralPacketBernsteinWeight K 1 N j y) = K 0 y := by
  have hone : bernsteinApproximation N (rpowTest 0 le_rfl) = 1 := by
    ext x
    simpa only [bernsteinApproximation.apply, rpowTest, ContinuousMap.coe_mk, Real.rpow_zero,
      smul_eq_mul, mul_one, ContinuousMap.one_apply] using bernstein.probability N x
  have hf (x : I) : rpowTest 0 le_rfl x = 1 := Real.rpow_zero _
  have h := spectralPacketBernstein_eval_of_laplaceCombination ρ c hK N (rpowTest 0 le_rfl)
  simp only [hf, Complex.ofReal_one, one_mul, hone] at h
  rw [h, hK 0 le_rfl]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_energyPoint_rpow (ρ i) 0 le_rfl]
  simp only [ContinuousMap.one_apply, Real.rpow_zero]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
