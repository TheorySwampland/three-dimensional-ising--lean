module

public import StressTensor.Orbit.Basic
public import UniqueCFT.Lattice.Even.Readout

/-! The product of two orbit averages is integrated over two independent
physical configurations, while its spins are sampled from one common law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTInfra.Foundation

variable {k : ℕ} {a D : ℝ}
variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι]
    {ρ : Measure X} [IsFiniteMeasure ρ] {W : X → ℝ} {u : X → ι → Site}

def sample (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (ρ : Measure X) (W : X → ℝ) (u : X → ι → Site) (σ : SpinConfiguration) : ℝ :=
  ∫ x, W x * spinProduct ν p a (u x) σ ∂ρ

theorem measurable_product (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (hu : Measurable u) (hW : Measurable W) :
    Measurable (fun t : SpinConfiguration × X =>
      W t.2 * spinProduct ν p a (u t.2) t.1) := by
  refine (hW.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ => ?_)
  exact (spin_measurable.comp (measurable_fst.prodMk
    (((measurable_pi_apply i).comp hu).comp measurable_snd))).div_const _

theorem measurable_sample (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (hu : Measurable u) (hW : Measurable W) :
    Measurable (sample ν p a ρ W u) :=
  ((measurable_product ν p a hu hW).stronglyMeasurable.integral_prod_right
    (ν := ρ)).measurable

theorem abs_product (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (u : ι → Site) (σ : SpinConfiguration) :
    |spinProduct ν p a u σ| = (1 / |normalization ν p a|) ^ Fintype.card ι := by
  simp only [spinProduct, Finset.abs_prod, abs_div, abs_spin, Finset.prod_const, Finset.card_univ]

theorem integrable_product (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (hu : Measurable u) (hW : Measurable W) (hD : ∀ x, |W x| ≤ D) :
    Integrable (fun t : SpinConfiguration × X =>
      W t.2 * spinProduct ν p a (u t.2) t.1) (ν.val.toMeasure.prod ρ) := by
  refine Integrable.of_bound (measurable_product ν p a hu hW).aestronglyMeasurable
    (D * (1 / |normalization ν p a|) ^ Fintype.card ι) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_product]
  exact mul_le_mul_of_nonneg_right (hD t.2) (by positivity)

theorem integrable_sample (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (hu : Measurable u) (hW : Measurable W) (hD : ∀ x, |W x| ≤ D) :
    Integrable (sample ν p a ρ W u) ν.val.toMeasure :=
  (integrable_product ν p a (ρ := ρ) hu hW hD).integral_prod_left

theorem integrable_density (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (hu : Measurable u) (hW : Measurable W) (hD : ∀ x, |W x| ≤ D) :
    Integrable (fun x => W x * indexedDensity ν p a (u x)) ρ := by
  simpa only [indexedDensity, integral_const_mul] using
    (integrable_product ν p a (ρ := ρ) hu hW hD).integral_prod_right

theorem integral_sample (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (hu : Measurable u) (hW : Measurable W) (hD : ∀ x, |W x| ≤ D) :
    (∫ σ, sample ν p a ρ W u σ ∂ν.val.toMeasure) =
      ∫ x, W x * indexedDensity ν p a (u x) ∂ρ := by
  unfold sample
  rw [integral_integral_swap (integrable_product ν p a (ρ := ρ) hu hW hD)]
  simp only [integral_const_mul, indexedDensity]

variable {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ]

theorem sample_pair (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (ρ : Measure X) (η : Measure Y) [IsFiniteMeasure ρ] [IsFiniteMeasure η]
    (W : X → ℝ) (V : Y → ℝ) (u : X → ι → Site) (v : Y → κ → Site)
    (σ : SpinConfiguration) :
    sample ν p a ρ W u σ * sample ν p a η V v σ =
      sample ν p a (ρ.prod η) (fun z => W z.1 * V z.2)
        (fun z => Sum.elim (u z.1) (v z.2)) σ := by
  unfold sample
  rw [← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [spinProduct, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  exact mul_mul_mul_comm _ _ _ _

omit [Fintype ι] [Fintype κ] in
theorem measurable_sites_pair {v : Y → κ → Site} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z : X × Y => Sum.elim (u z.1) (v z.2)) := by
  apply Measurable.of_eval
  rintro (i | j)
  · exact ((measurable_pi_apply i).comp hu).comp measurable_fst
  · exact ((measurable_pi_apply j).comp hv).comp measurable_snd

theorem measurable_sites (b : Branch k) (P : Grid a) : Measurable (sites b P) :=
  Measurable.of_eval fun i =>
    (measurable_of_countable (orbitSite (b i))).comp (P.measurable.comp (measurable_pi_apply i.1))

theorem average_eq_sample (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (b : Branch k) (R : ℝ) (W : Config 2 k → ℝ) :
    average ν p P b R W = sample ν p a (configurationVolume R k) W (sites b P) := rfl

end StressTensor.Orbit
end
