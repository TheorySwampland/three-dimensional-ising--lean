module

public import StressTensor.Affine.Coupled

/-! Transfer a single masked score estimate to the original spin
noise pair, either retaining both observations or averaging the noise. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality.Coupling

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound noiseMean)
open UniqueCFT.Observation.Mixture (measurePreserving_report)

variable {ν : CriticalState} {D : Finset Site} {b : Site → ℝ} {u : Site → Point 2}
    {γ : Site → ℝ} {T : Finset ↥D} {C : ℝ}

theorem report_preserving (ν : CriticalState) (b : Site → ℝ) (T : Finset ↥D) :
    MeasurePreserving (fun z : SpinConfiguration × Ward.Noise D => report D b T z.1 z.2)
      (ν.val.toMeasure.prod (Ward.noise D))
      (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0)) := by
  let S := fun ω => select T (signal D b ω) 0
  have hp := (pattern_preserving ν D).prod (select_preserving T)
  have hr := (measurePreserving_report (prior ν D) S (prior_nonneg ν D)).comp hp
  have he : (fun z : SpinConfiguration × Ward.Noise D => report D b T z.1 z.2) =
      UniqueCFT.Observation.Mixture.report S ∘
        Prod.map (UniqueCFT.Entropy.readPattern (stencil D)) (fun w => select T w.1 w.2) := by
    funext z
    simp only [Function.comp_apply,UniqueCFT.Observation.Mixture.report,Prod.map,
      S,signal_read,report,select_shift,add_comm]
  rw [he]
  exact hr

theorem spin_bound
    (h : L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
      (score ν D b u γ) C) :
    L2Bound (ν.val.toMeasure.prod (Ward.noise D)) (spinScore ν b u γ T) C :=
  h.comp (report_preserving ν b T)

theorem mean_bound
    (h : L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
      (score ν D b u γ) C) :
    L2Bound ν.val.toMeasure (meanScore ν D b u γ T) C := by
  refine (noiseMean_bound (spin_bound h)).congr (Filter.Eventually.of_forall fun σ => ?_)
  exact (meanScore_pair ν D b u γ T σ).symm

end StressTensor.Affine.Locality.Coupling
