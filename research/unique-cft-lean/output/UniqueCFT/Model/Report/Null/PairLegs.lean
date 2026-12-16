module

public import UniqueCFT.Model.Report.Null.PairFrame
public import UniqueCFT.Model.Report.Profile.OuterSample

/-! An exact identification of every exterior leg at finite
resolution. No convergence or truncation is involved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Profile
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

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
    {q : A ⊗[ℝ] Space P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart b q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)

open Rigidity.Profile (Grid placeGrid)

variable {ι : Type*} [Fintype ι]

include hq hp ho hspin hg

theorem pair_outerLegs (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    (k : ℕ) (y : Grid (ι × Fin 3)) :
    outerLegs F (fun i => scalarFrame hμ hcf A (v i)) k y =
      Arc.Far.bundle (fun i => shiftA A P.menu.A (placeGrid y i)
        (F.pairSection ((F.pairTransfer.symm.toLinearMap^k) (v i)))) := by
  rw [outerLegs_apply]
  simp only [F.pair_inverse_pow G hq hp ho hspin hg,F.pair_input]

end UniqueCFT.Report.Null.LevelFamily
end
