module

public import StressTensor.Affine.Norm.Basic
public import UniqueCFT.Lattice.Overlap.Input
public import UniqueCFT.Observation.MixtureFactor

/-! A bounded exterior change of posterior may depend measurably on an
enlarged report. The location variables remain in the original patch. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open MeasureTheory Filter UniqueCFT.Overlap UniqueCFT.Observation.Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {Y : Type*} [MeasurableSpace Y]

/-- Normalization is pointwise. The weight may read every halo site
outside the open patch, including sites on its boundary. -/
structure Reweight (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (s : ℕ) (l : ℝ) (x : Site) (U : Y → Space D) (w : Y → State D → ℝ) : Prop where
  measurable : ∀ ω, Measurable (fun a => w a ω)
  nonneg : ∀ a ω, 0 ≤ w a ω
  bound : ∀ a ω, w a ω ≤ 2
  total : ∀ a, ∑ ω, Norm.outerPrior ν D b (Norm.patch D s l x) (U a) ω * w a ω = 1
  outside : ∀ a ω ω', (∀ i : ↥(stencil D),
    l * s ≤ (latticeRadius (i.val - x) : ℝ) → ω i = ω' i) → w a ω = w a ω'

variable {ν : CriticalState} {D : Finset Site} {b : Site → ℝ} {s : ℕ} {l : ℝ} {x : Site}
    {U : Y → Space D} {w : Y → State D → ℝ}

theorem Reweight.one (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (s : ℕ) (l : ℝ) (x : Site) (U : Y → Space D) :
    Reweight ν D b s l x U (fun _ _ => 1) := by
  refine ⟨fun _ => measurable_const, fun _ _ => zero_le_one, fun _ _ => by norm_num,
    fun a => ?_, fun _ _ _ _ => rfl⟩
  simp only [mul_one]
  exact sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D) _

theorem Reweight.posterior_measurable (h : Reweight ν D b s l x U w)
    (hu : Measurable U) (ω : State D) :
    Measurable (fun a => Norm.outerPrior ν D b (Norm.patch D s l x) (U a) ω * w a ω) :=
  ((measurable_posterior _ _ _).comp hu).mul (h.measurable ω)

theorem Reweight.posterior_nonneg (h : Reweight ν D b s l x U w)
    (a : Y) (ω : State D) :
    0 ≤ Norm.outerPrior ν D b (Norm.patch D s l x) (U a) ω * w a ω :=
  mul_nonneg (UniqueCFT.Observation.Mixture.posterior_nonneg _ _ (prior_nonneg ν D) (prior_total ν D) _ _) (h.nonneg _ _)

/-- The local estimate at one patch size. Uniformity in the velocity
constant is only needed after the patch scale has been fixed. -/
def WeightedBound (ν : CriticalState) (dmax l : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop,
    ∀ (D : Finset Site) (b : Site → ℝ), (∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) →
    ∀ (x : Site) (T : Finset ↥D) (v : Site → ℝ) (d : Fin 3),
      (∀ i, |v i| ≤ H * s) →
      (∀ i j, |v i - v j| ≤ H * latticeRadius (i - j)) →
      (∀ i, l * s / 2 ≤ latticeRadius (i - x) → v i = 0) →
    ∀ {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ] (U : Y → Space D),
      MeasurePreserving U ρ (Norm.outerLaw ν D b (Norm.patch D s l x) T) →
    ∀ w : Y → State D → ℝ, Reweight ν D b s l x U w →
      Norm.CoefficientBound ρ (fun a ω => Norm.outerPrior ν D b (Norm.patch D s l x) (U a) ω * w a ω)
        (Norm.innerSignal D b (Norm.patch D s l x))
        (Norm.innerDirection D b (Norm.patch D s l x) (Norm.axis v d)) C

end StressTensor.Affine.Collision
end
