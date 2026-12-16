module

public import UniqueCFT.Model.Report.Spatial.Reflection
public import UniqueCFT.Model.Report.Null.LevelProjection

/-! On each energy level the geometric generators coincide almost
everywhere with composition by the corresponding field motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Cube

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory
open _root_.UniqueCFT.Radial _root_.UniqueCFT.Report.Null

local notation "e₀" => _root_.UniqueCFT.Radial.axis

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem axisReflection_level (i : Fin 3) (d : ℝ) (w : level hcf.1 d) :
    (levelReflect hμ hcf d (e₀ i) w).val.val =ᵐ[μ.toMeasure]
      w.val.val ∘ (action.motion (axisReflection i)).rigid.sample := by
  rw [levelReflect_val,reflect_val,axisReflection_rigid]
  exact reflectLp_ae hμ _ _

theorem exchange_level (i j : Fin 3) (d : ℝ) (w : level hcf.1 d) :
    (levelReflect hμ hcf d (e₀ j - e₀ i) w).val.val =ᵐ[μ.toMeasure]
      w.val.val ∘ (action.motion (exchange i j)).rigid.sample := by
  rw [levelReflect_val,reflect_val,exchange_rigid]
  exact reflectLp_ae hμ _ _

end UniqueCFT.Report.Spatial.Cube
end
