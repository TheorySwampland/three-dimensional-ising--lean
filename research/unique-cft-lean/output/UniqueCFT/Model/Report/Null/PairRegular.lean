module

public import UniqueCFT.Model.Report.Null.PairFamily
public import UniqueCFT.Model.Report.Profile.Shift
public import UniqueCFT.Lattice.Report.Profile.MarkedScheme
public import UniqueCFT.Analysis.Rigidity.Ward.Clear

/-! Regularity of the actual marked kernel with an additional
energy-three slot, including the entire real coefficient algebra. -/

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

open Rigidity.Profile (separation)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (G.act Cube.negative) ℓ)

include hq hp ho hspin hg hℓ

theorem pair_regular :
    let _ := inducedGroup A
    let _ := inducedSpace A
    Rigidity.Ward.RegularKernel (markedKernel (Option ι) ℓ F.pairSection F.pairTransfer n) := by
  let _ := inducedGroup A
  let _ := inducedSpace A
  let _ := inducedComplete A
  let _ := inducedGroup (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
  let _ := inducedSpace (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
  have S := critical_solved hq hp (Arc.report_matches b D q) ho hs hk hf
  have ht := marked_scheme (Option ι) S hp ho hn hℓ (family_shift F hq hp)
    (F.pair_motion G ho hp hspin hg S)
  dsimp only
  intro u
  let T := ContinuousMultilinearMap.apply ℝ
    (fun _ : Option ι => A ⊗[ℝ] ↥(scalarLevel hμ hcf)) A u
  exact (T.contDiff (n := 1)).comp_contDiffOn (ht.smooth.of_le (by simp))

end UniqueCFT.Report.Null.LevelFamily
end
