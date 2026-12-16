module

public import UniqueCFT.Lattice.Roll.Saturation
public import UniqueCFT.Entropy.Roll.Window

/-! The logarithmic time kernel controls the ordinary compact-interval
integral. This estimate uses only the original masked readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Saturation
open Selection MeasureTheory Filter Set Real QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {α δ A B v g m : ℝ} {t e : ℕ → ℝ}
    {w : ℕ → ℝ → ℝ} {q : ℝ → ℝ → ℝ}

theorem compact_bound (ν : CriticalState) {w : ℝ → ℝ} {ε : ℝ} (T : ℝ)
    (hm : Mask (angleMask w) ε) (hα : 0 < α) (hv : 0 < v) (hab : A ≤ B)
    (hp : 0 < m) (hk : ∀ u ∈ Icc A B, m ≤ timeKernel α u) :
    m * (∫ u in A..B, masked (planeEntropy ν) w v (T+u)) ≤
      2 * (∫ u, deficit ν w T v u ∂timeMeasure α) := by
  let f := fun u => timeKernel α u * deficit ν w T v u
  have hi : Integrable f :=
    (timeMeasure.integrable_iff hα _).mp (deficit_integrable ν hm hα hv T)
  have hn (u : ℝ) : 0 ≤ f u :=
    mul_nonneg (timeKernel_nonneg hα u) (deficit_nonneg ν hm hv T u)
  rw [intervalIntegral.integral_of_le hab, timeMeasure.integral hα, ← integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (.of_forall hn) (s := Ioc A B)) two_pos.le)
  rw [← integral_const_mul]
  apply integral_mono_ae (((masked_integrable (planeStripEntropy ν) hm v T A B).1).const_mul _)
    (hi.integrableOn.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have he : masked (planeEntropy ν) w v (T+u) ≤ 2 * deficit ν w T v u :=
    angle_secant (planeStripEntropy ν) hm (exp_pos _) hv
  have hx := mul_le_mul_of_nonneg_right (hk u (Ioc_subset_Icc_self hu))
    (deficit_nonneg ν hm hv T u)
  unfold f
  linarith only [mul_le_mul_of_nonneg_left he hp.le,hx]

theorem masked_small (hm : ∀ j, Mask (angleMask (w j)) (e j)) (hα : 0 < α)
    (hs : Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) (t j+s)) q)
    (hq : ArmLaw q g) (hab : A ≤ B) (hδ : 0 < δ) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      (∫ u in A..B, masked (planeEntropy ν) (w j) v (t j+u)) ≤ δ := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (continuous_timeKernel α).continuousOn
  have hp := timeKernel_pos hα z
  have hu := deficit_small hm hα hs hq (half_pos (mul_pos hp hδ))
  filter_upwards [self_mem_nhdsWithin,hu] with v hv hh
  filter_upwards [hh] with j hj
  have ht := compact_bound ν (t j) (hm j) hα hv hab hp (fun _ h => hz h)
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht,hj]

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
