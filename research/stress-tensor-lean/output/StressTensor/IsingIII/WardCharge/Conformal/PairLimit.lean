module

public import StressTensor.IsingIII.WardCharge.Conformal.Compact
public import StressTensor.IsingIII.WardCharge.Conformal.Window
import StressTensor.IsingIII.WardCharge.UniformIntegral

/-! Magnetic pair fusion commutes with the integral defining a local
conformal charge. The spectators can move as the pair shrinks. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {Δ c : ℝ} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}
    {χ : RealTest} {q e f : Point 2}

/-- A single neighborhood in the product filter ensures integrability
of the magnetic pair reading before the two directions are subtracted. -/
theorem integrable_ends (hK : IsSmoothOffDiagonal K)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (hs : IsSeparated (Fin.cons q x) y)
    (hx : ConstantNear χ (Fin.cons q x)) (hy : ConstantNear χ y)
    (g : Generator) (A : Fin k → Tensor) (he : radius e = 1) :
    ∀ᶠ w : ℝ × (Config 2 k × Config 2 m) in (𝓝[>] 0) ×ˢ 𝓝 (x,y),
      Integrable (integrand K w.2.1 (ends w.2.2 q e w.1) A g χ) volume := by
  filter_upwards [nearby_ends hs hx hy he] with w hw
  exact integrand_integrable hK (window_test g hc)
    (separated_window hw.1 hw.2.1 hw.2.2 g) A

/-- The integrated charge and the underlying kernel have the same cubic
pair coefficient for arbitrary converging mixed backgrounds. -/
theorem tendsto_chargePair (hU : UniformFusion Δ K c) (hl : HasSeparatedLimit ν z ℓ K)
    (hK : IsSmoothOffDiagonal K) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hs : IsSeparated (Fin.cons q x) y)
    (hx : ConstantNear χ (Fin.cons q x)) (hy : ConstantNear χ y)
    (g : Generator) (A : Fin k → Tensor) (he : radius e = 1) (hf : radius f = 1) :
    Tendsto (fun w : ℝ × (Config 2 k × Config 2 m) =>
      (chargePair Δ K w.2.1 w.2.2 A g χ q e w.1 -
        chargePair Δ K w.2.1 w.2.2 A g χ q f w.1) / w.1 ^ 3)
      ((𝓝[>] 0) ×ˢ 𝓝 (x,y))
      (𝓝 (c * charge K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ)) := by
  have hH := window_test g hc
  have hw := separated_window hs hx hy g
  have hi := integrable_ends hK hc hs hx hy g A he
  have hj := integrable_ends hK hc hs hx hy g A hf
  have hL := integrand_integrable hK hH hw (Fin.cons (Primary.shear e f) A)
  have hu := uniform_window hU hl hK hH hw A he hf
  have hlim := tendsto_integral_of_uniform hH.1.isCompact.measurableSet
    hH.1.isCompact.measure_lt_top hu
    ((hi.and hj).mono fun w h =>
      ((h.1.const_mul _).sub (h.2.const_mul _)).div_const (w.1 ^ 3))
    (hL.const_mul c) (fun u hu => by
      simp only [integrand_zero _ _ _ _ hu, mul_zero, sub_zero, zero_div, implies_true, and_self])
  rw [integral_const_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hi, hj] with w hi' hj'
  rw [integral_div, integral_sub (hi'.const_mul _) (hj'.const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

end StressTensor.IsingIII.WardCharge.Conformal
end
