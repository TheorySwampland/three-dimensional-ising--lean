module

public import UniqueCFT.Observation.CellLaw
public import UniqueCFT.Observation.GaussianShift
public import UniqueCFT.Observation.Mixture

/-! A finite random signal plus independent Gaussian noise. The same
finite mixture is obtained as a density against pure noise and as a
projection of the original signal-noise coupling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture

open MeasureTheory ProbabilityTheory

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gaussian report of a finite signal on a product sample space. -/
def report (S : Ω → E) (z : Ω × E) : E := S z.1 + z.2

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Mixture of the shifted laws with nonnegative real weights. -/
theorem densityMeasure_eq_sum (p : Ω → ℝ) (S : Ω → E) (hp : ∀ j, 0 ≤ p j) :
    densityMeasure (stdGaussian E) (density p S) =
      Measure.sum fun j => ENNReal.ofReal (p j) •
        densityMeasure (stdGaussian E) (Gaussian.kernel (S j)) := by
  let q := fun j => ENNReal.ofReal (p j) •
    (fun y => ENNReal.ofReal (Gaussian.kernel (S j) y))
  have hm (j : Ω) : Measurable (q j) :=
    measurable_const.mul (Gaussian.continuous_kernel (S j)).measurable.ennreal_ofReal
  have he : (fun y => ENNReal.ofReal (density p S y)) = ∑' j, q j := by
    funext y
    rw [tsum_fintype, Finset.sum_apply, density,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hp j) (Gaussian.kernel_pos _ _).le)]
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (hp j)
  rw [densityMeasure, he, withDensity_tsum hm]
  refine congrArg Measure.sum (funext fun j => ?_)
  exact withDensity_smul' _ _ ENNReal.ofReal_ne_top

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem measurable_report (S : Ω → E) : Measurable (report S) :=
  ((measurable_of_finite S).comp measurable_fst).add measurable_snd

/-- Project the original product coupling to the observed field. The
identity holds for arbitrary finite nonnegative weights, normalized or not. -/
theorem measurePreserving_report (p : Ω → ℝ) (S : Ω → E) (hp : ∀ j, 0 ≤ p j) :
    MeasurePreserving (report S) ((finiteLaw p).prod (stdGaussian E))
      (densityMeasure (stdGaussian E) (density p S)) := by
  have hm := measurable_report S
  refine ⟨hm, ?_⟩
  rw [finiteLaw, Measure.prod_sum_left, Measure.map_sum hm.aemeasurable,
    densityMeasure_eq_sum p S hp]
  refine congrArg Measure.sum (funext fun j => ?_)
  rw [Measure.prod_smul_left, Measure.dirac_prod, Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm measurable_prodMk_left]
  have he : report S ∘ Prod.mk j = fun y => y + S j := funext fun _ => add_comm _ _
  rw [he, Gaussian.map_add_eq_densityMeasure]

/-- The report remains valid when the spin and noise coordinates have
already been realized as a pair on a larger coupling. -/
theorem measurePreserving_report_of_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p : Ω → ℝ) (S : Ω → E) (hp : ∀ j, 0 ≤ p j) {σ : X → Ω} {Z : X → E}
    (h : MeasurePreserving (fun x => (σ x, Z x)) μ ((finiteLaw p).prod (stdGaussian E))) :
    MeasurePreserving (fun x => S (σ x) + Z x) μ
      (densityMeasure (stdGaussian E) (density p S)) :=
  (measurePreserving_report p S hp).comp h

end UniqueCFT.Observation.Mixture
end
