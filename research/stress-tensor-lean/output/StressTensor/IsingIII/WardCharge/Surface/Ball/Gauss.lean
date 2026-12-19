module

public import StressTensor.IsingIII.WardCharge.Surface.Ball.Limit
import StressTensor.IsingIII.WardCharge.Surface.Ball.Parts
import StressTensor.IsingIII.WardCharge.Surface.Cutoff
import StressTensor.IsingIII.WardCharge.Surface.Polar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Derive the ordinary Gauss formula on every physical ball from
compactly supported integration by parts and Euclidean polar coordinates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface.Ball

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {r ε : ℝ} {F : Point 2 → Point 2}

def reading (F : Point 2 → Point 2) (o : Point 2) (t : ℝ) : ℝ :=
  t ^ 2 * ∫ w, F (point o t w) ⬝ᵥ normal w ∂area

theorem reading_continuous (hF : Continuous F) (o : Point 2) :
    Continuous (reading F o) := by
  have hi : Continuous (fun z : ℝ × Direction => F (point o z.1 z.2) ⬝ᵥ normal z.2) :=
    (hF.comp (point_continuous o)).dotProduct (normal_continuous.comp continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ := area)
    (f := fun t w => F (point o t w) ⬝ᵥ normal w) hi isCompact_univ
  rw [show (area.restrict Set.univ) = area from Measure.restrict_univ] at h
  exact (continuous_id.pow 2).mul h

private theorem divergence_layer (hF : ContDiff ℝ 1 F) (o : Point 2)
    (hr : 0 < r) (hp : 0 < ε) (hlt : ε < r) :
    (∫ u, edge r ε (radius (u-o)) * divField F u) =
      -(∫ t in Set.Ioi (0 : ℝ), deriv (edge r ε) t * reading F o t) := by
  obtain ⟨χ,hc,he,hd⟩ := radial_cutoff o hr hp hlt
  obtain ⟨hi,hm⟩ := compact_parts hF hc
  simp_rw [← he]
  rw [hm, polar_integral o hi]
  refine congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  have hgrad (w : Direction) : (fun i => partialTest i χ (point o t w)) =
      deriv (edge r ε) t • normal w := funext fun i => hd t ht w i
  simp only [hgrad, dotProduct_smul, smul_eq_mul, integral_const_mul, reading]
  exact mul_left_comm _ _ _

/-- The area factor and orientation follow from the Euclidean polar
formula and the radial derivative with total mass minus one. -/
theorem gauss (o : Point 2) (hr : 0 < r) (F : Point 2 → Point 2)
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (∫ u in interiorSet o r, divField F u) =
      r ^ 2 * ∫ w, F (point o r w) ⬝ᵥ normal w ∂area := by
  have ht := volume_limit o hr (divField_integrable hF hc)
  have hb := (tendsto_edge (F := reading F o) hr (Eventually.of_forall
    fun _ => (reading_continuous hF.continuous o).continuousAt)).neg
  rw [neg_neg] at hb
  refine tendsto_nhds_unique (ht.congr' ?_) hb
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with ε hp hlt
  exact divergence_layer hF o hr hp hlt

end StressTensor.IsingIII.WardCharge.Surface.Ball
end
