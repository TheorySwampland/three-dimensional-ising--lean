module

public import UniqueCFT.Field.CoulombReflection
import NonzeroQFT.AngularDensityUniqueness

/-! The patch with a negative-time insertion and three positive-time insertions
determines harmonicity on the entire punctured configuration space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {A : ℝ}

private theorem opposite_patch :
    ∃ z : Config 2 4, Function.Injective z ∧
      ∀ᶠ y : Config 2 4 in 𝓝 z, Function.Injective y ∧ y 0 0 < 0 ∧ ∀ j : Fin 3, 0 < y j.succ 0 := by
  let z : Config 2 4 := fun i => ![2 * (i.val : ℝ) - 1, 0, 0]
  have hi : Function.Injective z := by
    intro i j hij
    have h : 2 * (i.val : ℝ) - 1 = 2 * (j.val : ℝ) - 1 := congrFun hij 0
    apply Fin.val_injective
    exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith)
  have hn : z 0 0 < 0 := by norm_num [z]
  have hp (j : Fin 3) : 0 < z j.succ 0 := by fin_cases j <;> norm_num [z]
  have hc (i : Fin 4) : ContinuousAt (fun u : Config 2 4 => u i 0) z :=
    ((continuous_apply (0 : Fin 3)).comp (continuous_apply i)).continuousAt
  exact ⟨z, hi, Filter.Eventually.and ((isOpen_setOf_injective_config 2 4).mem_nhds hi)
    (Filter.Eventually.and ((hc 0).eventually (gt_mem_nhds hn))
      (eventually_all.mpr fun j => (hc j.succ).eventually (lt_mem_nhds (hp j))))⟩

/-- Harmonicity of the four-point kernel after the reflected stencil
norm estimate has been verified. The other insertion times are arbitrary. -/
theorem laplacian3_fourth_of_tendsto
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (h₂ : ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v))
    (ht : ∀ w : Point 2, w 0 < 0 → Tendsto (fun h => diffLaplacian h
      (fun u => diffLaplacian h (reflectedNewton A u) w) w) (𝓝[>] 0) (𝓝 0))
    {x : Config 2 4} (hx : Function.Injective x) :
    laplacian3 (fun u => K 4 ![u, x 1, x 2, x 3]) (x 0) = 0 := by
  obtain ⟨z, hz, hp⟩ := opposite_patch
  refine laplacian3_first_of_germ (separated_kernel_analytic (ν := ν) hμ hK 4) hz ?_ hx
  filter_upwards [hp] with y hy
  exact laplacian3_fourth_on_negative_side_of_tendsto (ν := ν) hμ hK h₂
    hy.1 hy.2.1 hy.2.2 (ht _ hy.2.1)

end UniqueCFT
end
