module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Inversion.Exterior
public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Inversion.Kernel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-! Kelvin inversion transports the conservation law to the weighted
matrix coefficient of a primary inside the punctured unit ball. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open Filter UniqueCFT UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Conservation.Inversion
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {u v : Space μ} {x : Point 2}

private theorem weighted_differentiable (hv : Mode hcf.1 d v)
    (hx : x ≠ 0) (hx' : radius x < 1/4) (u : Space μ) :
    DifferentiableAt ℝ (fun z => sqLength z ^ (d - 3) * ⟪u, fieldAt hμ hcf.1 d v z⟫) x := by
  have ha := RadialAnalytic.fieldAt_analytic_inside hμ hcf hv
    (show radius x < 1 by linarith only [hx'])
  exact ((differentiable_sq x).rpow_const (.inl (sqLength_pos hx).ne')).mul
    ((innerSL ℝ u).differentiableAt.comp x ha.differentiableAt)

/-- A symmetric traceless conserved spin-two tensor has vanishing
weighted divergence against every primary. The reflection sign is
allowed to be either of the two real characters. -/
theorem inverted_divergence (W : Tensor →ₗ[ℝ] Space μ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hs : ∀ A, W A.transpose = W A) (ht : W 1 = 0)
    (hm : ∀ A, Mode hcf.1 3 (W A))
    (hr : ∀ w ≠ 0, ∀ A, W (transform (householder w) A) = ε • reflect hμ w (W A))
    (hd : ∀ j, (∑ i, descendant hμ hcf.1 3 (axis i) (W (Matrix.single i j 1))) = 0)
    {d : ℝ} {v : Space μ} (hv : UniqueCFT.Radial.Primary hμ hcf.1 d v)
    {x : Point 2} (hx : x ≠ 0) (hx' : radius x < 1/4) (j : Fin 3) :
    StressTensor.Conservation.Inversion.divergence
      (fun k l z => sqLength z ^ (d - 3) * ⟪entries W k l, fieldAt hμ hcf.1 d v z⟫) x j = 0 := by
  have hne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hJ : Conserved hμ hcf.1 3 (entries W) :=
    ⟨entries_symm hs, fun i j => hm (Matrix.single i j 1), hd⟩
  have hF := centered_exterior hμ hcf d v (far_inverse hx hx')
  have hpos : 0 < (1/4:ℝ) := by norm_num
  have hlt : (1/4:ℝ) < 1 := by norm_num
  refine divergence_zero hx hne (fun i j => weighted_differentiable hμ hcf hv.mode hx hx' _)
    (fun i j => insert_differentiable hμ hcf (hJ.mode i j) hpos hlt hF) ?_ ?_ ?_
    (exterior_divergence hμ hcf hJ hpos hlt hF) j
  · intro i j
    rw [hJ.symm i j]
  · rw [← sum_inner]
    simp only [insertAt, ← Finset.smul_sum, ← map_sum, ← Submodule.coe_sum, entries_trace ht,
      Submodule.coe_zero, map_zero, smul_zero, inner_zero_left]
  · intro i j
    have hc : Continuous radius := by unfold radius; fun_prop
    filter_upwards [eventually_ne_nhds hx, (hc.tendsto x).eventually_lt_const hx'] with z hz hz'
    exact reflected_pullback hμ hcf W hm hr hv hz hz' i j

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
