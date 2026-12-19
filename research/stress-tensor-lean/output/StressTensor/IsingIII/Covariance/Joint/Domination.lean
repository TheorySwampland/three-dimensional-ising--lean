module

public import StressTensor.IsingIII.Covariance.Joint.Bound
import StressTensor.Agreement.Cell
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! A product majorant localizes the base point and handles both
the singular diagonal and the unbounded relative displacement. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology

variable {g : Site → ℝ} {F : Point 2 × Point 2 → ℝ}

/-- The diagonal in base/displacement coordinates has measure zero. -/
theorem ae_relative_ne : ∀ᵐ p : Point 2 × Point 2 ∂volume, p.2 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Point 2)))).ae
    (volume.ae_ne (0 : Point 2))

/-- One integrable bound works for every positive mesh up to unit spacing. -/
theorem domination (hg : ∃ B : ℝ, 0 < B ∧ ∀ z : Site, |g z| ≤ B / (1 + radius (latticePoint 1 z)) ^ 6)
    (hF : Controlled F) :
    ∃ b : Point 2 × Point 2 → ℝ, Integrable b volume ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ᵐ p ∂volume, ‖step g F a p‖ ≤ b p := by
  obtain ⟨S, hS, hoff⟩ := hF.support
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  obtain ⟨M, hM, hb⟩ := hF.bound
  obtain ⟨B, hB, hg⟩ := hg
  let K : Set (Point 2) := Metric.closedBall 0 (R + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  let w := K.indicator (fun _ => B * M)
  have hw : Integrable w volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  refine ⟨fun p => w p.1 * majorant p.2, ?_, fun a ha ha' => ?_⟩
  · rw [Measure.volume_eq_prod]
    exact hw.mul_prod integrable_majorant
  filter_upwards [ae_relative_ne] with p hp
  by_cases hy : p.1 ∈ K
  · rw [step_eq, show w p.1 = B * M from Set.indicator_of_mem hy _]
    exact scaledSample_bound hB hg hM (hb _) ha hp
  have hout : latticePoint a (roundSite a p.1) ∉ S := by
    intro h
    apply hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have he : ‖latticePoint a (roundSite a p.1) - p.1‖ ≤ a / 2 :=
      (norm_fst_le _).trans (Agreement.locate_bound (m := 0) ha (p.1, 0))
    have hu := norm_le_norm_sub_add p.1 (latticePoint a (roundSite a p.1))
    rw [norm_sub_rev] at hu
    linarith only [hu, he, hR _ h, ha']
  simp only [step, table, hoff _ hout, mul_zero, zero_div, norm_zero,
    show w p.1 = 0 from Set.indicator_of_notMem hy _, zero_mul, le_refl]

end StressTensor.IsingIII.Covariance.Joint
end
