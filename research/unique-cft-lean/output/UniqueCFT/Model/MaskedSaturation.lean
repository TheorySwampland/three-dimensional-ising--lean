module

public import UniqueCFT.Model.Shared
public import UniqueCFT.Lattice.Inner.Saturation.Budget

/-!
A retained-angle budget on the reconstructed plane already gives
saturation. The continuum pulse row tests the arm law furnished directly
by this budget. Its nonnegative excess integrates to zero under the
strictly positive time density. No unmasked straight-slope limit or
scale covariance of the field enters the argument.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Filter Set Real MeasureTheory Selection
open Entropy Entropy.Sweep Entropy.Sweep.Inner.Saturation Entropy.Pulse
open Geometry.Wedge Geometry.RayCut Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2} {α y : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

theorem pulses_of_budget
    (hb : NetBudget (vacuum R) (planeNet (completedGround hμ hR).net) α y)
    (hs : TrialRows hμ hR) :
    let M := planeNet (completedGround hμ hR).net
    ∀ᵐ s : ℝ, Nonempty (PulseRow (vacuum R) (M (diskAt (exp s) 0))
      (netContact (vacuum R) M (exp s)) (physicalStrip μ (2*exp s))) := by
  filter_upwards [hb.finite, ae_exp_iff.mpr hs] with s hd hr
  obtain ⟨q,hq⟩ := hr.row (completed_mean_tests hμ hR (exp_pos s))
  rw [diskAt_zero, planeNet_disk]
  exact ⟨q.pulseRow_of_tests (vacuum_information R) (completedGround hμ hR).locality
    (completed_reflection hμ hR) hq hd.2⟩

theorem saturation_of_budget (hα : 0 < α)
    (hb : NetBudget (vacuum R) (planeNet (completedGround hμ hR).net) α
      (stripAverage physicalStrip α μ))
    (hs : TrialRows hμ hR) :
    NetSaturation (vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ) := by
  let M := planeNet (completedGround hμ hR).net
  have hr := pulses_of_budget hμ hR hb hs
  have hi := (timeMeasure.integrable_iff hα (stripDensity physicalStrip μ)).mpr
    ((physical_strip ν p).density_integrable ⟨_, hμ⟩ hα)
  have hl : stripDensity physicalStrip μ ≤ᵐ[timeMeasure α] netSlope (vacuum R) M := by
    apply (timeMeasure.ae_iff hα).mpr
    filter_upwards [hb.finite,hr] with s hd hp
    exact mul_le_mul_of_nonneg_left
      (hp.some.strip_le_slope (vacuum_information R) hd.2) (exp_pos s).le
  have he : stripDensity physicalStrip μ =ᵐ[timeMeasure α] netSlope (vacuum R) M := by
    apply (integral_eq_iff_of_ae_le hi hb.integrable hl).mp
    refine le_antisymm (integral_mono_ae hi hb.integrable hl) ?_
    rw [timeMeasure.integral hα (stripDensity physicalStrip μ)]
    exact hb.bound
  apply ae_exp_iff.mp
  filter_upwards [hb.finite,hr,(timeMeasure.ae_iff hα).mp he] with s hd hp hu
  exact saturatedDisk_of_upper (vacuum_information R) hd.2 hp
    (mul_left_cancel₀ (exp_pos s).ne' hu.symm).le

theorem ray_of_saturation (D : CutData (completedKinematics hμ hR).system)
    (hs : TrialRows hμ hR)
    (hsat : NetSaturation (vacuum R) (planeNet (completedGround hμ hR).net) (physicalStrip μ)) :
    ∀ u w : ℝ, 0 < u → 0 < w → (completedGround hμ hR).net.alg (tube u u w) =
      (completedGround hμ hR).net.cut (quad u⁻¹) := by
  intro u w hu hw
  refine Modular.Table.Tile.cone (completedKinematics hμ hR) D
    (vacuum_information R) (completed_local hμ hR) ?_ hu hw
  rw [TrialRows,ae_restrict_iff' measurableSet_Ioi] at hs
  rw [NetSaturation,ae_restrict_iff' measurableSet_Ioi] at hsat
  filter_upwards [hs,hsat] with r hr ha
  intro hp
  exact ⟨_,_,(ha hp).2.1,(ha hp).2.2.1,(hr hp).tiles⟩

end UniqueCFT.GNS
end
