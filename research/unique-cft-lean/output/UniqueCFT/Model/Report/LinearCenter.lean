module

public import UniqueCFT.Model.Report.Spatial.CenterChart
public import UniqueCFT.Model.Report.Projection.CenterInjective

/-! The physical center of the strong analytic chart embeds in the
symmetric level-three eigenspace. Hence its genuine sphere pairing
is positive definite and controls the chart norm. -/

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

theorem center_injective : Function.Injective (L.center hμ hcf hL hr) := by
  let _ : TopologicalSpace P.menu.A := ⊥
  let _ : DiscreteTopology P.menu.A := ⟨rfl⟩
  let _ : MeasurableSpace P.menu.A := ⊤
  let _ : MeasurableSingletonClass P.menu.A := ⟨fun _ => trivial⟩
  intro u v he
  have hz := (map_sub (L.center hμ hcf hL hr) u v).trans (sub_eq_zero.mpr he)
  have hx : L.observation (u-v) = 0 :=
    Projection.center_injective hμ hcf L.state.fixed L.state.sound L.state.eligible
      L.state.stationary hL hr C.ratio L.action L.spectral.odd L.buffer L.spectral.transfer
      L.layers (L.direction (u-v)) (L.fixed_direction _) (L.admissible _).cube hz
  exact sub_eq_zero.mp (L.injective (hx.trans (map_zero _).symm))

theorem planeCenter_injective :
    Function.Injective ((L.planeCenter hμ hcf hL hr).comp L.germ.Base.subtypeL) :=
  L.center_injective hμ hcf hL hr

theorem center_bound :
    ∃ c > (0:ℝ), ∀ v : L.germ.Base, ‖v‖ ≤ c*‖L.center hμ hcf hL hr v‖ :=
  L.center_bound_of_injective hμ hcf hL hr (L.center_injective hμ hcf hL hr)

theorem center_positive (v : L.germ.Base) (hv : v ≠ 0) :
    0 < Rigidity.Arc.centerForm (L.center hμ hcf hL hr) v v :=
  Rigidity.Arc.centerForm_positive _ (L.center_injective hμ hcf hL hr) v hv

theorem exists_center :
    ∃ (mesh : ℕ → ℝ) (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
      (hcf : IsConformalField L.state.μ L.state.Δ)
      (R : ℝ) (hL : Local L.state.K R) (hr : R < 1/2),
      0 < R ∧ Function.Injective (L.center hμ hcf hL hr) ∧
        ∃ c > (0:ℝ), ∀ v : L.germ.Base, ‖v‖ ≤ c*‖L.center hμ hcf hL hr v‖ := by
  obtain ⟨_,_,_,hμ,_⟩ := L.state.fixed.realized
  have hcf := conformal_field_of_scale_limit (ν := ν) hμ L.state.sound.scale
  obtain ⟨R,hR,hr,hL⟩ := L.state.fixed.support
  have hr' := hr.trans (P.radius_lt D.slot)
  exact ⟨_,hμ,hcf,R,hL,hr',hR,L.center_injective hμ hcf hL hr',L.center_bound hμ hcf hL hr'⟩

end UniqueCFT.Report.Radial.CubeChart
end
