module

public import UniqueCFT.Model.Report.Spatial.Generators
public import UniqueCFT.Model.Report.Spatial.Transport
public import UniqueCFT.Model.Report.Null.RealMode
public import UniqueCFT.Lattice.Report.Spatial.Fixed

/-! All coordinate reflections, transpositions and central inversion
act on the original section used by the finite-ring construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.MenuAction

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Lift Null
open _root_.UniqueCFT.Radial (level central axis)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    (q : MenuAction Cube.action P.menu)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n) (ho : Odd n)

include ho hs hk hf in
theorem central_invariant :
    ∀ᵐ X ∂μ.toMeasure, ∀ b,
      (K (_root_.UniqueCFT.Radial.central.sample X)).mass (q.act Cube.negative b) =
        (K X).mass b := by
  have ht := (q.symmetric Cube.negative).fixed ho hs hk hf
  change ∀ᵐ X ∂μ.toMeasure, ∀ b,
    (K (Cube.negative.motion.rigid.sample X)).mass (q.act Cube.negative b) = (K X).mass b at ht
  rw [Cube.motion_negative] at ht
  exact ht

variable [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

include ho in
theorem axis_section (i : Fin 3) (d : ℝ) :
    ∀ y, Cube.action.reading q.act (Cube.axisReflection i)
        ((realMode hμ hcf h hs hk hf hL hr hn d).U y) =
      (realMode hμ hcf h hs hk hf hL hr hn d).U (levelReflect hμ hcf d (axis i) y) := by
  rw [realMode_section]
  exact Cube.action.radial_motion hμ hcf hL h.realized q.act _
    ((q.symmetric _).fixed ho hs hk hf) d _ (Cube.axisReflection_level hμ hcf i d)

include ho in
theorem exchange_section (i j : Fin 3) (d : ℝ) :
    ∀ y, Cube.action.reading q.act (Cube.exchange i j)
        ((realMode hμ hcf h hs hk hf hL hr hn d).U y) =
      (realMode hμ hcf h hs hk hf hL hr hn d).U (levelReflect hμ hcf d (axis j-axis i) y) := by
  rw [realMode_section]
  exact Cube.action.radial_motion hμ hcf hL h.realized q.act _
    ((q.symmetric _).fixed ho hs hk hf) d _ (Cube.exchange_level hμ hcf i j d)

end UniqueCFT.Report.Spatial.MenuAction
end
