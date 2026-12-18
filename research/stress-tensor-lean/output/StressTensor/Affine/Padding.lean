module

public import StressTensor.Affine.Covariance
public import StressTensor.Ward.Restriction

/-! Zero strength on the deleted observations is exactly the restricted
experiment. The equality holds for every real perturbation parameter,
so it passes to the actual score at a fixed report. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation.Gaussian (kernel kernel_zero kernel_split)
open UniqueCFT.Observation.Mixture (density)
open StressTensor.Ward (restriction restrictNoise splitNoise)

def padded (E : Finset Site) (b : Site → ℝ) (i : Site) := if i ∈ E then b i else 0

variable {D E : Finset Site} (h : E ⊆ D) (ν : CriticalState) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ)

theorem perturb_pad (σ : SpinConfiguration) (t : ℝ) :
    restriction h (rawSignal D (padded E b) σ + t • rawDirection D (padded E b) u γ σ) =
      rawSignal E b σ + t • rawDirection E b u γ σ := by
  ext i
  simp [padded,rawSignal,rawDirection,i.property]

theorem perturb_zero (D E : Finset Site) (b : Site → ℝ) (u : Site → Point 2)
    (γ : Site → ℝ) (σ : SpinConfiguration) (t : ℝ) :
    restriction (Finset.sdiff_subset : D \ E ⊆ D)
      (rawSignal D (padded E b) σ + t • rawDirection D (padded E b) u γ σ) = 0 := by
  ext i
  simp [padded,rawSignal,rawDirection,(Finset.mem_sdiff.mp i.property).2]

theorem density_pad (t : ℝ) (y : Space D) :
    density (prior ν D) (signal D (padded E b) + t • direction D (padded E b) u γ) y =
      density (prior ν E) (signal E b + t • direction E b u γ) (restriction h y) := by
  rw [density_perturb, density_perturb]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  let z := rawSignal D (padded E b) σ + t • rawDirection D (padded E b) u γ σ
  dsimp only
  rw [kernel_split (splitNoise h)]
  change kernel (restriction h z) (restriction h y) *
    kernel (restriction (Finset.sdiff_subset : D \ E ⊆ D) z)
      (restriction (Finset.sdiff_subset : D \ E ⊆ D) y) = _
  unfold z
  rw [perturb_pad, perturb_zero, kernel_zero, mul_one]

theorem score_pad (y : Space D) :
    score ν D (padded E b) u γ y = score ν E b u γ (restriction h y) := by
  have hd := score_derivative ν D (padded E b) u γ y
  simp_rw [density_pad h] at hd
  exact hd.unique (score_derivative ν E b u γ _)

theorem score_congr {y z : Space D} (hy : ∀ i : ↥D, b i.val ≠ 0 → y i = z i) :
    score ν D b u γ y = score ν D b u γ z := by
  let E := D.filter (fun i => b i ≠ 0)
  have he : E ⊆ D := Finset.filter_subset _ _
  have hx : restriction he y = restriction he z := by
    ext i
    exact hy ⟨i.val, he i.property⟩ (Finset.mem_filter.mp i.property).2
  let b' := padded E b
  have hs : ∀ i : ↥D, b' i = b i := by
    intro i
    by_cases hb : b i = 0 <;> simp [b',padded,E,i.property,hb]
  have hs' : signal D b' = signal D b := by
    unfold signal
    have hz : rawSignal D b' = rawSignal D b := by
      funext σ
      ext i
      simp only [rawSignal,WithLp.ofLp_toLp,hs]
    rw [hz]
  have hd : direction D b' u γ = direction D b u γ := by
    unfold direction
    have hz : rawDirection D b' u γ = rawDirection D b u γ := by
      funext σ
      ext i
      simp only [rawDirection,WithLp.ofLp_toLp,hs]
    rw [hz]
  have hz : score ν D b' u γ = score ν D b u γ := by rw [score,score,hs',hd]
  rw [← hz, score_pad he, score_pad he, hx]

variable {S : Finset ↥D} {T : Finset ↥E}
    (hT : ∀ i : ↥E, i ∈ T ↔ (⟨i.val, h i.property⟩ : ↥D) ∈ S)
include hT

theorem report_pad (σ : SpinConfiguration) (w : Ward.Noise D) :
    restriction h (report D (padded E b) S σ w) = report E b T σ (restrictNoise h w) := by
  ext i
  simp only [restriction,report,restrictNoise,select_apply,WithLp.ofLp_toLp,hT,
    PiLp.add_apply,rawSignal,padded,ite_eq_left i.property]

theorem score_report_pad (σ : SpinConfiguration) (w : Ward.Noise D) :
    score ν D (padded E b) u γ (report D (padded E b) S σ w) =
      score ν E b u γ (report E b T σ (restrictNoise h w)) := by
  rw [score_pad h, report_pad h b hT]

theorem meanScore_pad (σ : SpinConfiguration) :
    meanScore ν D (padded E b) u γ S σ = meanScore ν E b u γ T σ := by
  rw [meanScore_pair, meanScore_pair]
  have hp := Ward.restrictNoise_preserving h
  have hm : Measurable (fun w => score ν E b u γ (report E b T σ w)) := by
    simp only [report, select_shift]
    exact (score_continuous ν E b u γ).measurable.comp
      ((select_preserving T).measurable.add measurable_const)
  change (∫ w, _ ∂Ward.noise D) = ∫ w, _ ∂Ward.noise E
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall (score_report_pad h ν b u γ hT σ))

end StressTensor.Affine
end
