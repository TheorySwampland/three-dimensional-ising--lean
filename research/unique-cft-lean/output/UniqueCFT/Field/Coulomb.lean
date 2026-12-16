module

public import UniqueCFT.Field.CoulombPatch
public import UniqueCFT.Analysis.SecondDifference

/-! A Coulomb two-point function forces harmonicity of the connected
four-point function in the first insertion away from the other three
points. No scaling hypothesis, contact term or sign of the amplitude is
needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {A : ℝ}

/-- The squared reflected norm of every small negative-side Laplacian
stencil tends to zero when the two-point law is Newtonian. -/
theorem tendsto_reflectedNewton_norm (A : ℝ) (x : Point 2) (hx : x 0 < 0) :
    Tendsto (fun h => diffLaplacian h (fun u => diffLaplacian h (reflectedNewton A u) x) x)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_diffLaplacian_kernel (H := reflectedNewton A)
    (contDiffAt_reflectedNewton A hx) (eventually_laplacian3_reflectedNewton A hx)

/-- Reflection positivity first makes the ordinary four-point kernel
harmonic on the opposite-side patch. Analyticity propagates the equation
to every separated configuration. -/
theorem laplacian3_fourth_eq_zero
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    {x : Config 2 4} (hx : Function.Injective x) :
    laplacian3 (fun u => K 4 ![u, x 1, x 2, x 3]) (x 0) = 0 :=
  laplacian3_fourth_of_tendsto (ν := ν) hμ hK h₂ (tendsto_reflectedNewton_norm A) hx

/-- Each Wick product has the same harmonicity, so the deficit is harmonic
in its first variable on the complement of the three remaining insertions. -/
theorem laplacian3_fourthDeficit_eq_zero
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    {x : Config 2 4} (hx : Function.Injective x) :
    laplacian3 (fun u => fourthKernelDeficit K ![u, x 1, x 2, x 3]) (x 0) = 0 :=
  laplacian3_fourthDeficit_of_kernel h₂ (separated_kernel_analytic (ν := ν) hμ hK 4 x hx) hx
    (laplacian3_fourth_eq_zero (ν := ν) hμ hK h₂ hx)

end UniqueCFT
end
