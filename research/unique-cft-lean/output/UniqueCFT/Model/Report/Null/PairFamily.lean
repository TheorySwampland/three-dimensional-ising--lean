module

public import UniqueCFT.Model.Report.Null.PairMotion
public import UniqueCFT.Model.Report.Null.LevelPairing

/-! The marked section, the invertible propagation and the invisible
defect of a physical level family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Spatial
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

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
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)

def pairSection : A ⊗[ℝ] ↥(scalarLevel hμ hcf) →ₗ[A] A ⊗[ℝ] ↥(localized P.menu.A) :=
  PairMarker.J hμ hcf h hs hk hf hL hr hn (F.marker 3)

def pairTransfer : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) ≃ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :=
  LinearEquiv.ofBijective (PairMarker.C hμ hcf h hs hk hf hL hr hn (F.marker 3))
    ((Module.End.isUnit_iff _).mp (PairMarker.unit hμ hcf h hs hk hf hL hr hn (F.marker 3)))

theorem pairSection_apply (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    F.pairSection y = (F.marker 3).M (levelInclude hμ hcf A 3 y) := rfl

theorem pairTransfer_apply (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    F.pairTransfer y = levelProject hμ hcf A 3 ((F.marker 3).C (levelInclude hμ hcf A 3 y)) := rfl

theorem pairStep : F.scalarStep = (n:A)^3 • F.pairTransfer.toLinearMap := rfl

theorem pair_residue (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    coefficient b.residue.toLinearMap (F.pairSection y) =
      radialSection hμ hcf hL h.realized 3 (coefficient b.residue.toLinearMap y).val :=
  PairMarker.residue_J hμ hcf h hs hk hf hL hr hn (F.marker 3) y

theorem pairTransfer_residue (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    coefficient b.residue.toLinearMap (F.pairTransfer y) =
      Real.exp (-Real.log (n:ℝ)*3) • coefficient b.residue.toLinearMap y :=
  PairMarker.residue_C hμ hcf h hs hk hf hL hr hn (F.marker 3) y

theorem scalarStep_nilpotent : (F.scalarStep - 1)^b.order = 0 :=
  PairMarker.nilpotent hμ hcf h hs hk hf hL hr hn (F.marker 3)

theorem pair_nilpotent : ((n:A)^3 • F.pairTransfer.toLinearMap - 1 : Module.End A _)^b.order = 0 :=
  F.scalarStep_nilpotent

theorem pair_motion (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu) (ho : Odd n) (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report b D q)) (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Arc.Posterior.reverse w a q (Arc.report b D q) (F.pairSection y) -
      F.pairSection (F.pairTransfer y) ∈ Resampling.extended b w a q := by
  rw [← F.reverse 3,← F.invisible 3]
  exact PairMarker.motion hμ hcf h hs hk hf hL hr hn (F.marker 3) (F.normalized 3)
    G ho (F.invisible 3) (F.reverse 3) hp hs' hg S y

end UniqueCFT.Report.Null.LevelFamily
end
