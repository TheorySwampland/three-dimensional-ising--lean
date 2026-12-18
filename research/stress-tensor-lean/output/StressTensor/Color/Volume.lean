module

public import StressTensor.Color.Representation
import UniqueCFT.Model.Report.Null.AnnulusAction
import UniqueCFT.Analysis.HarmonicProfile
import StressTensor.Orbit.Basic

/-! Independent changes of variables in reflected magnetic legs,
followed by restriction to the observation cube. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial UniqueCFT.Sampling
open StressTensor.Separation StressTensor.Cone

variable {n : ℕ} {R : ℝ} {f : Fin n → RealTest}

theorem act_volume (g : Fin 4) : MeasurePreserving (act g) := by
  have h₁ : act 1 = ⇑(mirror (axis 0)).motion := by
    funext x i
    rw [mirror_axis]
    fin_cases i <;> norm_num [act]
  have h₂ : act 2 = ⇑(mirror (axis 1)).motion := by
    funext x i
    rw [mirror_axis]
    fin_cases i <;> norm_num [act]
  have ha : MeasurePreserving (act 1) := by
    rw [h₁]
    exact UniqueCFT.Report.Null.mirror_volume _
  have hb : MeasurePreserving (act 2) := by
    rw [h₂]
    exact UniqueCFT.Report.Null.mirror_volume _
  fin_cases g
  · change MeasurePreserving (act 0)
    rw [show act 0 = id from funext act_zero]
    exact MeasurePreserving.id _
  · exact ha
  · exact hb
  · change MeasurePreserving (act (op 1 2))
    rw [show act (op 1 2) = act 1 ∘ act 2 from funext (act_op 1 2)]
    exact ha.comp hb

theorem reflected_integral (σ : Fin n → Fin 4) {F : Config 2 n → ℝ} (hi : Integrable F) :
    Integrable (fun z : Config 2 n => F (fun i => act (σ i) (z i))) ∧
    (∫ z, F z) = ∫ z : Config 2 n, F (fun i => act (σ i) (z i)) := by
  have hp : MeasurePreserving (fun z : Config 2 n => fun i => act (σ i) (z i)) :=
    volume_preserving_pi (fun i => act_volume (σ i))
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have hm : AEStronglyMeasurable F (volume.map (fun z : Config 2 n =>
      fun i => act (σ i) (z i))) := by rw [hp.map_eq]; exact hi.aestronglyMeasurable
  rw [← integral_map hp.aemeasurable hm, hp.map_eq]

theorem confine {F : Config 2 n → ℝ} (hi : Integrable F)
    (hs : ∀ z, F z ≠ 0 → ∀ i, ‖z i‖ ≤ R) :
    Integrable F (configurationVolume R n) ∧
    (∫ z, F z ∂configurationVolume R n) = ∫ z, F z := by
  rw [configurationVolume, localVolume, ← Measure.restrict_pi_pi]
  refine ⟨hi.restrict, setIntegral_eq_integral_of_forall_compl_eq_zero ?_⟩
  intro z hz
  by_contra h
  exact hz (fun i _ => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hs z h i))

theorem confine_branch (E : MatrixElement) (σ : Fin n → Fin 4)
    (hf : ∀ i, tsupport ⇑(f i) ⊆ inside R) (hi : Integrable (branch E f σ)) :
    Integrable (branch E f σ) (configurationVolume R n) ∧
    (∫ z, branch E f σ z ∂configurationVolume R n) = ∫ z, branch E f σ z := by
  refine confine hi fun z hz i => ?_
  have he : (∏ j, f j (z j)) ≠ 0 := left_ne_zero_of_mul hz
  have hx := hf i (subset_tsupport _ (Finset.prod_ne_zero_iff.mp he i (Finset.mem_univ _)))
  exact (UniqueCFT.norm_le_euclidean_radius _).trans (show radius (z i) < R from hx).le

end StressTensor.Color
end
