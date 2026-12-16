module

public import UniqueCFT.Model.Report.Spatial.CubeChart
public import UniqueCFT.Model.Report.Projection.Center
public import UniqueCFT.Analysis.Rigidity.Arc.Transport

/-! Center coordinates of the cubic strong germ. The scalar at
energy three is read after including each direction in the radial
space of table log likelihoods. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.CubeChart

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (scalarLevel)
open scoped Classical RealInnerProductSpace

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (L : CubeChart D C x)
    {mesh : ℕ → ℝ} {R : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
    (hcf : IsConformalField L.state.μ L.state.Δ)
    (hL : Local L.state.K R) (hr : R < 1/2)

def center : L.germ.Base →L[ℝ] ↥(scalarLevel hμ hcf) :=
  (Projection.center hμ hcf hL hr w a).comp L.direction

theorem center_apply (v : L.germ.Base) :
    L.center hμ hcf hL hr v = Projection.center hμ hcf hL hr w a (L.direction v) := rfl

theorem center_form (u v : L.germ.Base) :
    Rigidity.Arc.centerForm (L.center hμ hcf hL hr) u v =
      ⟪Projection.center hμ hcf hL hr w a (L.direction u),
        Projection.center hμ hcf hL hr w a (L.direction v)⟫ := rfl

theorem center_bound_of_injective (h : Function.Injective (L.center hμ hcf hL hr)) :
    ∃ c > (0:ℝ), ∀ v : L.germ.Base, ‖v‖ ≤ c*‖L.center hμ hcf hL hr v‖ := by
  have : FiniteDimensional ℝ L.germ.Base := L.germ.split.finite
  let J := L.center hμ hcf hL hr
  obtain ⟨c,hc,hj⟩ := J.toLinearMap.injective_iff_antilipschitz.mp h
  refine ⟨c,hc,fun v => ?_⟩
  have he : dist v 0 ≤ c * dist (J v) (J 0) := hj.le_mul_dist v 0
  rw [map_zero,dist_zero_right,dist_zero_right] at he
  exact he

end UniqueCFT.Report.Radial.CubeChart
end
