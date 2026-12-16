module

public import UniqueCFT.Model.Report.Null.PairMany
public import UniqueCFT.Model.Report.Null.PairFrame
public import UniqueCFT.Model.Report.Profile.OuterEval
public import UniqueCFT.Analysis.Rigidity.Ward.Regulated

/-! At energy three every scalar insertion into a physical exterior
kernel gives exactly the corresponding coordinate of the marked
Ward kernel. This is an equality on separated configurations. -/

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

open Filter Rigidity.Profile
open Rigidity.Ward (extendSlots)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (G.act Cube.negative) ℓ)

include hq hp ho hspin hg hℓ

theorem pair_outer (l : A →ₗ[ℝ] ℝ) (x : Config (Option ι)) (hx : x ∈ (separation (Option ι)).region)
    (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) (w' : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Rigidity.Profile.kernel n (realCoupling F (outerLevel 3)) (realTable F ℓ l (outerLevel 3))
      x (outerArgs (fun i => scalarFrame hμ hcf A (v i)) (scalarFrame hμ hcf A w')) =
      l (markedKernel (Option ι) ℓ F.pairSection F.pairTransfer n x (extendSlots v w')) := by
  let d : Option ι → ℝ := outerLevel 3
  let u := outerArgs (e := 3) (fun i => scalarFrame hμ hcf A (v i)) (scalarFrame hμ hcf A w')
  have ht := (critical_real F hq hp (Arc.report_matches b D q) ho hℓ l d).limit hx
  refine tendsto_nhds_unique ((ht.eval_const u).congr fun k => ?_)
    (F.pair_many G hq hp ho hspin hg hℓ x hx (extendSlots v w') l)
  rw [real_normalized]
  apply congrArg l
  apply congrArg ℓ
  apply congrArg Arc.Far.bundle
  funext i
  apply congrArg (shiftA A P.menu.A _)
  have he (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
      Frame.input F 3 (((Frame.transfer F 3).symm.toContinuousLinearMap^k)
        (scalarFrame hμ hcf A y)) = F.pairSection ((F.pairTransfer.symm.toLinearMap^k) y) := by
    rw [F.pair_inverse_pow G hq hp ho hspin hg,F.pair_input]
  cases i with
  | none => exact he w'
  | some i => exact he (v i)

end UniqueCFT.Report.Null.LevelFamily
end
