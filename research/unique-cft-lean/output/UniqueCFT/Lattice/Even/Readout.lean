module

public import UniqueCFT.Lattice.Even.Pair
import NonzeroQFT.SelectionGibbs

/-! Windowed observations of the critical spin configuration. Integrating
a product of readouts against the spin law gives exactly the weighted
cross covariance of the sampled sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (correlate)

variable {a : ℝ}

/-- A sampled field smeared with a weight on the observation ball.
Its normalization is that of the original full lattice. -/
def readout (ν : CriticalState) (p : NormalizationTest) (P : Grid a) (R : ℝ)
    (f : Point 2 → ℝ) (σ : SpinConfiguration) : ℝ :=
  (normalization ν p a)⁻¹ * ∫ x, f x * spinValue σ (P.site x) ∂localVolume R

theorem spin_measurable :
    Measurable (fun z : SpinConfiguration × Site => spinValue z.1 z.2) :=
  measurable_from_prod_countable_left fun x =>
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply x)

theorem abs_spin (σ : SpinConfiguration) (x : Site) : |spinValue σ x| = 1 := by
  unfold spinValue
  split <;> norm_num

variable (ν : CriticalState) (p : NormalizationTest) (P Q : Grid a) (R : ℝ)
    {f g : Point 2 → ℝ} {B C : ℝ}

theorem measurable_readout (hf : Measurable f) : Measurable (readout ν p P R f) := by
  have hm : Measurable (Function.uncurry (fun (σ : SpinConfiguration) (x : Point 2) =>
      f x * spinValue σ (P.site x))) :=
    (hf.comp measurable_snd).mul
      (spin_measurable.comp (measurable_fst.prodMk (P.measurable.comp measurable_snd)))
  exact measurable_const.mul
    (hm.stronglyMeasurable.integral_prod_right (ν := localVolume R)).measurable

theorem abs_readout_le (hb : ∀ x, |f x| ≤ B) (σ : SpinConfiguration) :
    |readout ν p P R f σ| ≤
      |(normalization ν p a)⁻¹| * ∫ _x, B ∂localVolume R := by
  rw [readout, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable_const B)
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_mul, abs_spin, mul_one]; exact hb x

theorem integrable_readout_mul (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, |g x| ≤ C) :
    Integrable (fun σ => readout ν p P R f σ * readout ν p Q R g σ) ν.val.toMeasure := by
  have hm := (measurable_readout ν p P R hf).mul (measurable_readout ν p Q R hg)
  have he (σ : SpinConfiguration) := mul_le_mul (abs_readout_le ν p P R hb σ)
    (abs_readout_le ν p Q R hc σ) (abs_nonneg _)
    ((abs_nonneg _).trans (abs_readout_le ν p P R hb σ))
  exact (integrable_const _).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_mul]; exact he σ)

private theorem readout_mul (f g : Point 2 → ℝ) (σ : SpinConfiguration) :
    readout ν p P R f σ * readout ν p Q R g σ =
      ∫ z, (f z.1 * g z.2 / normalization ν p a ^ 2) *
        (spinValue σ (P.site z.1) * spinValue σ (Q.site z.2))
        ∂(localVolume R).prod (localVolume R) := by
  unfold readout
  rw [mul_mul_mul_comm, ← integral_prod_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [div_eq_mul_inv]; ring)

theorem integral_readout_mul (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, |g x| ≤ C) :
    (∫ σ, readout ν p P R f σ * readout ν p Q R g σ ∂ν.val.toMeasure) =
      ∫ z, (f z.1 * g z.2) * pair ν p P Q z.1 z.2
        ∂(localVolume R).prod (localVolume R) := by
  let F (σ : SpinConfiguration) (z : Point 2 × Point 2) :=
    (f z.1 * g z.2 / normalization ν p a ^ 2) *
      (spinValue σ (P.site z.1) * spinValue σ (Q.site z.2))
  have hm : Measurable (Function.uncurry F) :=
    ((((hf.comp measurable_fst).mul (hg.comp measurable_snd)).div_const _).comp
      measurable_snd).mul
      ((spin_measurable.comp (measurable_fst.prodMk
        (P.measurable.comp (measurable_fst.comp measurable_snd)))).mul
        (spin_measurable.comp (measurable_fst.prodMk
          (Q.measurable.comp (measurable_snd.comp measurable_snd)))))
  have hi : Integrable (Function.uncurry F)
      (ν.val.toMeasure.prod ((localVolume R).prod (localVolume R))) := by
    refine (integrable_const (B * C / normalization ν p a ^ 2)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, abs_spin, mul_one, abs_div,
      abs_of_nonneg (sq_nonneg (normalization ν p a))]
    exact div_le_div_of_nonneg_right (mul_le_mul (hb _) (hc _) (abs_nonneg _)
      ((abs_nonneg _).trans (hb z.2.1))) (sq_nonneg _)
  simp_rw [readout_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [F, pair]
  rw [integral_const_mul]
  have hc' : (∫ σ, spinValue σ (P.site z.1) * spinValue σ (Q.site z.2) ∂ν.val.toMeasure) =
      ConstructiveQFT.Model.Ising3D.ScalingLimit.spinCorrelation ν (Q.site z.2 - P.site z.1) :=
    correlate ν _ _
  rw [hc']
  ring

end UniqueCFT.Sampling
end
