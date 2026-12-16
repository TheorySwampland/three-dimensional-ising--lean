module

public import UniqueCFT.Model.Report.Profile.SlotFix
public import UniqueCFT.Model.Report.Profile.FixedSlot

/-! A free energy-three leg evaluated on a scalar vector gives
the marked kernel with the same slot replaced. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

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
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (M : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart b q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (M.act Cube.negative) ℓ)

include hq hp ho hspin hg hℓ

theorem freeSlot_scalar (x : Config ι) (hx : x ∈ (separation ι).region)
    (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) (i : ι) (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    freeSlot G ℓ 3 x v i (scalarIn A hμ hcf y) =
      markedKernel ι ℓ G.pairSection G.pairTransfer n x (Function.update v i y) :=
  (freeSlot_fixed G ℓ x v i y).trans
    (fixedSlot_scalar G M hq hp ho hspin hg hℓ x hx (Function.update v i y))

end UniqueCFT.Report.Profile
end
