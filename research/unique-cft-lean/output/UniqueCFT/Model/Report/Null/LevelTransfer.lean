module

public import UniqueCFT.Model.Report.Null.LevelPairing
public import UniqueCFT.Model.Report.Spatial.Taylor
public import UniqueCFT.Model.Report.Spatial.FixedArc

/-! The degree-three scalar marking intertwines the derivative of
the restricted analytic germ with the physical scalar step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space BlockMap JetChart)
open _root_.UniqueCFT.Radial (scalarLevel)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    {B : BlockMap P n w a D.slot D.parameter} {q₀ : Space P.menu.A}

def planeRead (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    (G : MenuAction Cube.action P.menu) (M : JetChart D B q₀) :
    A ⊗[ℝ] ↥(M.plane G) →ₗ[A] A ⊗[ℝ] ↥(scalarLevel hμ hcf) :=
  (M.markChart ((levelProject hμ hcf A 3).comp (F.marker 3).L)).comp
    ((M.plane G).subtype.baseChange A)

theorem restricted_transfer (G : MenuAction Cube.action P.menu) (ho : Odd n)
    (M : JetChart D B q₀) (z : A ⊗[ℝ] ↥(M.plane G))
    (h₀ : q₀ = encoded P μ K w a) (hm : M.x ∈ M.plane G)
    (hz : coefficient b.residue.toLinearMap z = M.base G hm)
    (hstat : Arc.taylorValue b z (M.restrict G) = z)
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b
      (M.embedArc ((M.plane G).subtype.baseChange A z))
      (Arc.report b D (M.embedArc ((M.plane G).subtype.baseChange A z))))
    (y : A ⊗[ℝ] ↥(M.plane G)) :
    F.planeRead G M (Arc.taylorMap b z (M.restrict G) y) =
      F.scalarStep (F.planeRead G M y) := by
  have hu : q₀ ∈ D.inputs := h₀.symm ▸ stationary_input hs hk hf
  have hx := M.ambient_base G hm b z hz
  have he := (M.fixedArc G hm hu ho b z hz hstat).1
  have ht := F.plane_transfer G ho M z h₀ hx he y
  dsimp only at ht
  rw [M.taylor_restrict_apply G hm hu ho b z hz] at ht
  exact ht

end UniqueCFT.Report.Null.LevelFamily
end
