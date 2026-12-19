module

public import StressTensor.IsingIII.WardCharge.PairLimit
import StressTensor.IsingIII.WardCharge.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Pointwise consequences of compact magnetic fusion and the exact Ward
derivative at positive separation. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open MagneticPair
open scoped Topology

variable {K : MixedKernel} {Δ c : ℝ} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}
    {q e f : Point 2}

/-- The same coefficient governs a fixed background and an integrated
one. A singleton suffices for the former. -/
theorem tendsto_pair (hU : UniformFusion Δ K c) (hs : IsSeparated (Fin.cons q x) y)
    (A : Fin k → Tensor) (he : radius e = 1) (hf : radius f = 1) :
    Tendsto (fun r : ℝ =>
      (normalizedPair Δ K x y A q e r - normalizedPair Δ K x y A q f r) / r ^ 3)
      (𝓝[>] 0) (𝓝 (c * K (k + 1) m (Fin.cons q x) y (Fin.cons (Primary.shear e f) A))) := by
  have hsep : ∀ w ∈ ({(x, y, A)} : Set (Config 2 k × Config 2 m × (Fin k → Tensor))),
      IsSeparated (Fin.cons q w.1) w.2.1 := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    exact hw.symm ▸ hs
  exact (hU q _ isCompact_singleton hsep e f he hf).tendsto_at (Set.mem_singleton _)

/-- The two normalized magnetic pairs have exact dilation derivatives
at positive separations. Their difference yields the cubic weight by
one-sided limits of values alone. -/
theorem weight_of_pair {P Q W V : ℝ → ℝ} {a b : ℝ}
    (hP : Tendsto (fun r : ℝ => (P r - Q r) / r ^ 3) (𝓝[>] 0) (𝓝 a))
    (hW : Tendsto (fun r : ℝ => (W r - V r) / r ^ 3) (𝓝[>] 0) (𝓝 b))
    (hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt P (W r / r) r)
    (he : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt Q (V r / r) r) :
    b = 3 * a := by
  refine cubic_weight hP hW ?_
  filter_upwards [self_mem_nhdsWithin, hd, he] with r hr h₁ h₂
  change 0 < r at hr
  refine ((h₁.fun_sub h₂).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← sub_div, ← mul_div_assoc, pow_succ r 2, mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]
  · filter_upwards [Ioi_mem_nhds hr] with s hs
    exact mul_div_cancel₀ _ (pow_ne_zero 3 (ne_of_gt hs))

end StressTensor.IsingIII.WardCharge
