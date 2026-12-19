module

public import StressTensor.IsingIII.EvenCurrent.Cutoff.Support

/-! The moved cutoff differs from the fixed one only in the enlarged
annulus. Its gradient transforms by the conformal frame everywhere on
the regular domain and vanishes at the inverse pole. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology ContDiff

private theorem outside_difference {ψ χ : RealTest} {y : Point 2} {d : ℝ}
    (hψ : ⇑ψ =ᶠ[𝓝 y] fun _ => d) (hχ : ⇑χ =ᶠ[𝓝 y] fun _ => d) :
    y ∉ tsupport ⇑(ψ - χ) := by
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [hψ, hχ] with z hp hc
  rw [sub_apply, hp, hc, sub_self]
  rfl

/-- Pull the cutoff to image coordinates for all sufficiently small vector
parameters, keeping both boundary spheres outside the support of the difference. -/
theorem pull_cutoff {χ : RealTest} (hχ : RadialSpin.Odd.Cutoff χ) :
    ∀ᶠ b : Point 2 in 𝓝 0, ∃ ψ : RealTest, HasCompactSupport ⇑ψ ∧
      tsupport ⇑(ψ - χ) ⊆ {y | 1 / 16 < radius y ∧ radius y < 1 / 2} ∧
      (∀ y, specialDenom (-b) y ≤ 0 → ∀ i, partialTest i ψ y = 0) ∧
      ∀ x, 0 < specialDenom b x → ∀ k, partialTest k ψ (specialMap b x) =
        specialDenom b x * ∑ i, UniqueCFT.Observation.localFrame b x k i * partialTest i χ x := by
  have hb : ∀ᶠ b : Point 2 in 𝓝 0, ‖b‖ < 1 / 16 :=
    (continuous_norm.tendsto (0 : Point 2)).eventually_lt_const (by norm_num)
  filter_upwards [hb] with b hb'
  obtain ⟨ψ, hc, hmap, hone, hzero, hpole⟩ := pull_test hχ hb'.le
  refine ⟨ψ, hc, ?_, ?_, pull_partial hmap⟩
  · intro y hy
    constructor
    · refine lt_of_not_ge fun h => outside_difference (hone y h) ?_ hy
      exact hχ.one y (h.trans (by norm_num))
    · refine lt_of_not_ge fun h => outside_difference (hzero y (lt_of_lt_of_le (by norm_num) h))
        (hχ.zero y (le_trans (by norm_num) h)) hy
  · intro y hy i
    exact image_eq_zero_of_notMem_tsupport (outside_partial (hpole y hy) i)

end StressTensor.IsingIII.EvenCurrent
end
