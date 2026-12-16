module

public import UniqueCFT.Model.Report.Spatial.ArcInduction
public import UniqueCFT.Model.Report.Spatial.ArcAscent

/-! The reduced drift at a physical fixed tangent carries a relative
form whose value at the origin is the true sphere inner product.
The chosen field, locality radius and lower bound are supplied by
the fixed kernel of the same chart. -/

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

theorem actual_relative (hu : L.state.PosteriorUnique) :
    ∃ (mesh : ℕ → ℝ) (hμ : IsSubsequentialScalingLimit ν p mesh L.state.μ)
      (hcf : IsConformalField L.state.μ L.state.Δ)
      (R : ℝ) (hL : Local L.state.K R) (hr : R < 1/2),
      0 < R ∧ Function.Injective (L.center hμ hcf hL hr) ∧
      (∃ c > (0:ℝ), ∀ v : L.germ.Base, ‖v‖ ≤ c*‖L.center hμ hcf hL hr v‖) ∧
      ∃ B, B 0 = Rigidity.Arc.centerForm (L.center hμ hcf hL hr) ∧
        Rigidity.Relative B L.germ.drift := by
  let _ : TopologicalSpace P.menu.A := ⊥
  let _ : DiscreteTopology P.menu.A := ⟨rfl⟩
  let _ : MeasurableSpace P.menu.A := ⊤
  let _ : MeasurableSingletonClass P.menu.A := ⟨fun _ => trivial⟩
  obtain ⟨mesh,hμ,hcf,R,hL,hr,hR,hi,hb⟩ := L.exists_center
  exact ⟨mesh,hμ,hcf,R,hL,hr,hR,hi,hb,
    L.relative_of_rise hμ hcf hL hr hu (L.rise hμ hcf hL hr hu)⟩

theorem relative (hu : L.state.PosteriorUnique) :
    ∃ B, Rigidity.Relative B L.germ.drift := by
  obtain ⟨_,_,_,_,_,_,_,_,_,B,_,hB⟩ := L.actual_relative hu
  exact ⟨B,hB⟩

end UniqueCFT.Report.Radial.CubeChart
end
