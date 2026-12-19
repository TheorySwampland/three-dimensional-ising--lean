module

public import StressTensor.IsingIII.RadialSpin.Odd.Component.Entry
public import StressTensor.Conservation.Inversion.Covariance
public import StressTensor.RadialAnalytic.Interior
import StressTensor.Shear.Matrix.Single
import Mathlib.Tactic.Linarith

/-! A conserved radial current gives a differentiable, divergence-free
matrix of pairings against any sufficiently distant exterior test. -/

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

variable {F : Ambient μ} {r b : ℝ}

theorem insert_differentiable (hu : Mode hcf.1 d u) (hr : 0 < r) (hb : r < b)
    (hF : F ∈ localSpace μ (outsideAt x b)) :
    DifferentiableAt ℝ (fun z => ⟪insertAt hμ hcf.1 d u z r, F⟫) x := by
  have ha := (RadialAnalytic.fieldAt_offset hμ hcf hu x b).differentiableAt
  have hd := (Shear.Element.read hμ hcf.1 x b F).differentiableAt.comp x
    (ha.const_smul ((b^d)⁻¹))
  refine hd.congr_of_eventuallyEq ?_
  have hc : Continuous (fun z : Point 2 => r + radius (z-x)) := by unfold radius; fun_prop
  have hn : ∀ᶠ z in 𝓝 x, r + radius (z-x) < b :=
    (hc.tendsto x).eventually_lt_const (by simpa [radius_is_norm] using hb)
  filter_upwards [hn] with z hz
  have he := insert_offset hμ hcf hu (hr.trans hb) hr hz.le hF
  rw [add_sub_cancel] at he
  rw [he, Function.comp_apply, Pi.smul_apply, Shear.Element.read_apply,
    Submodule.coe_smul_of_tower, map_smul]
  rfl

theorem exterior_divergence {J : Field μ} (hJ : Conserved hμ hcf.1 d J)
    (hr : 0 < r) (hb : r < b) (hF : F ∈ localSpace μ (outsideAt x b)) (j : Fin 3) :
    StressTensor.Conservation.Inversion.divergence
      (fun i j z => ⟪insertAt hμ hcf.1 d (J i j) z r, F⟫) x j = 0 := by
  have he (i : Fin 3) : slope x i (fun z => ⟪insertAt hμ hcf.1 d (J i j) z r, F⟫) =
      ⟪insertAt hμ hcf.1 (d+1) (descendant hμ hcf.1 d (axis i) (J i j)) x r, F⟫ :=
    ((insert_differentiable hμ hcf (hJ.mode i j) hr hb hF).hasFDerivAt.hasLineDerivAt
      (axis i)).unique (insert_line_deriv hμ hcf (hJ.mode i j) hr hb hF (axis i))
  simp only [StressTensor.Conservation.Inversion.divergence, he, ← sum_inner]
  simp only [insertAt, ← Finset.smul_sum, ← map_sum, ← Submodule.coe_sum, hJ.div, Submodule.coe_zero,
    map_zero, smul_zero, inner_zero_left]

theorem centered_exterior (d : ℝ) (v : Space μ) (hx : 4 < radius x) :
    insertAt hμ hcf.1 d v 0 (1/4) ∈ localSpace μ (outsideAt x 1) := by
  refine localSpace_mono _ ?_ (insert_inside hμ hcf.1 d v 0 (by norm_num))
  intro z hz
  have hh := radius_triangle x z 0
  rw [sub_zero, radius_sub x z] at hh
  change radius (z-0) < 1/4 at hz
  change 1 < radius (z-x)
  linarith only [hh, hz, hx]

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
