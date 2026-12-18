module

public import StressTensor.Affine.Order
public import StressTensor.Affine.Exchange.Include

/-! Restricting a noisy origin cell, including the priority order and
the centering constant, on the original product probability space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (averageIncrement averageIncrement_apply cellIncrement)
open StressTensor.Affine.Exchange (restrictMask labelEmbedding visible_restrict average_restrict)
open StressTensor.Ward (restrictNoise restrictNoise_preserving)

variable {D E : Finset Site} (h : E ⊆ D) (ν : CriticalState) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (s : ℕ) (y : Site)

def restrictPair (z : CouplingSpace D) : CouplingSpace E := (z.1, restrictNoise h z.2)

theorem restrictPair_preserving :
    MeasurePreserving (restrictPair h) (spinLaw ν D) (spinLaw ν E) :=
  (MeasurePreserving.id ν.val.toMeasure).prod (restrictNoise_preserving h)

theorem masked_pad (P : Finset (Label D s y)) (z : CouplingSpace D) :
    masked ν D (padded E b) u γ (label D s y) P z =
      masked ν E b u γ (label E s y) (restrictMask (labelEmbedding h s y) P)
        (restrictPair h z) :=
  score_report_pad h ν b u γ (fun i => (visible_restrict h s y P i).symm) _ _

theorem contrast_pad (z : CouplingSpace D) :
    contrast ν D (padded E b) u γ (label D s y) (origin D s y) z =
      contrast ν E b u γ (label E s y) (origin E s y) (restrictPair h z) := by
  let e := labelEmbedding h s y
  let L := fun P z => masked ν E b u γ (label E s y) P (restrictPair h z)
  have he : masked ν D (padded E b) u γ (label D s y) =
      fun P => L (restrictMask e P) := funext fun P => funext (masked_pad h ν b u γ s y P)
  change averageIncrement (masked ν D (padded E b) u γ (label D s y))
    (e (origin E s y)) z = _
  rw [he, average_restrict]
  simp only [contrast,averageIncrement_apply, cellIncrement,Pi.sub_apply,L]

theorem centered_pad (z : CouplingSpace D) :
    centered ν D (padded E b) u γ (label D s y) (origin D s y) z =
      centered ν E b u γ (label E s y) (origin E s y) (restrictPair h z) := by
  have hp := restrictPair_preserving h ν
  have hm := (contrast_lp ν E b u γ (label E s y) (origin E s y)).aestronglyMeasurable
  have hi := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hm :
    AEStronglyMeasurable (contrast ν E b u γ (label E s y) (origin E s y))
      ((spinLaw ν D).map (restrictPair h)))
  rw [hp.map_eq] at hi
  simp only [centered_eq, contrast_pad h, hi]

include h in
theorem cell_pad (σ : SpinConfiguration) :
    cell ν D (padded E b) u γ (label D s y) (origin D s y) σ =
      cell ν E b u γ (label E s y) (origin E s y) σ := by
  rw [← centered_mean, ← centered_mean]
  have hp := restrictNoise_preserving h
  have hm := Ward.fluctuation_measurable ν E b u γ (label E s y) (origin E s y) σ
  simp only [centered]
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun w => centered_pad h ν b u γ s y (σ,w))

end StressTensor.Affine
end
