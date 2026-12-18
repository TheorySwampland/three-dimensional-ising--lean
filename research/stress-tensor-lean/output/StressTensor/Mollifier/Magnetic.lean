module

public import StressTensor.Mollifier.Magnetic.Order
public import StressTensor.Bump.Exchange
import StressTensor.Ward.Projection

/-! A single magnetic observation against an arbitrary L² test equals
the limit of integrals of its translated radial readings. The outer
test need not have any localization for this identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

open Filter MeasureTheory QFTInfra.Foundation Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Diamond.Domain.Magnetic.Plane (vector)
open Magnetic
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {f : RealTest} {r : ℝ}

theorem magnetic (hμ : IsSubsequentialScalingLimit ν p a μ) (hf : HasCompactSupport ⇑f)
    (G : Lp ℝ 2 μ.toMeasure) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), Integrable (fun x => f x * ⟪G,vector hμ (Bump.centered r x)⟫) volume) ∧
    Tendsto (fun r => ∫ x, f x * ⟪G,vector hμ (Bump.centered r x)⟫)
      (𝓝[>] 0) (𝓝 ⟪G,vector hμ f⟫) := by
  let H := fun x => f x • (1 : Tensor)
  have hH : IsTensorTest H := Ward.scalar_window hf
  have hf' : diagonal H = f := by
    ext x
    rw [diagonal_apply hH]
    simp [H]
  obtain ⟨hi,ht⟩ := Bump.recover (fun _ hk => ⟨0,order hμ G hk⟩) (linear hμ G) hH
  have hw (r : ℝ) (hr : 0 < r) :
      (fun t => reading hμ G (fun y => Bump.φ r (y-t) • H t)) =
      (fun t => f t * ⟪G,vector hμ (Bump.centered r t)⟫) := by
    funext t
    have he : diagonal (window (Bump.φ r) H t) = f t • Bump.centered r t := by
      ext y
      rw [diagonal_apply (window_test (Bump.unit hr) hH t)]
      change Bump.φ r (y-t) * (f t * (1 : Tensor) 0 0) = f t * Bump.centered r t y
      rw [Bump.centered_apply, Matrix.one_apply_eq,mul_one,mul_comm]
    change ⟪G,vector hμ (diagonal (window (Bump.φ r) H t))⟫ = _
    rw [he,vector_smul,real_inner_smul_right]
  constructor
  · filter_upwards [hi,self_mem_nhdsWithin] with r hi' hr
    rwa [← hw r hr]
  rw [show reading hμ G H = ⟪G,vector hμ f⟫ by rw [reading,hf']] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [hw r hr]

end StressTensor.Mollifier
end
