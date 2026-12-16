module

public import UniqueCFT.Model.Report.Null.PairFamily
public import UniqueCFT.Model.Report.Null.FamilyLaw
public import UniqueCFT.Model.Report.Profile.Shift
public import UniqueCFT.Lattice.Report.Profile.MarkedScheme
public import UniqueCFT.Lattice.Report.Profile.ManyScheme
public import UniqueCFT.Lattice.Report.Profile.ManyScalar

/-! Jointly differentiable stationary kernels of arbitrary finite
arity in the projected physical scalar sector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Spatial Rigidity.Profile
open Rigidity.Arc (inducedGroup inducedSpace)
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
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
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (G : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart b q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel G.act g).SymmetricRing w q)


variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (G.act Cube.negative) ℓ)

include hq hp ho hspin hg hℓ

theorem pair_many (x : Config ι) (hx : x ∈ (separation ι).region) :
    Profile.ManyLimit ℓ F.pairSection F.pairTransfer n x
      (Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n x) := by
  have S := Profile.critical_solved hq hp (Arc.report_matches b D q) ho hs hk hf
  have ht := Profile.marked_scheme ι S hp ho hn hℓ (Profile.family_shift F hq hp)
    (F.pair_motion G ho hp hspin hg S)
  let _ := inducedGroup (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
  let _ := inducedSpace (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
  have hv := Profile.ManyLimit.of_scheme (ι := ι) (x := x) (J := F.pairSection)
    (C := F.pairTransfer) ht (Profile.markOutput_apply ℓ) (fun _ => rfl) hx
  exact hv

theorem pair_joint (x : Config ι) (hx : x ∈ (separation ι).region) :
    let _ := inducedGroup (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    let _ := inducedSpace (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
    let _ := inducedGroup A
    let _ := inducedSpace A
    Rigidity.Ward.Joint (Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n) x := by
  have S := Profile.critical_solved hq hp (Arc.report_matches b D q) ho hs hk hf
  exact Profile.marked_joint_of_scheme
    (Profile.marked_scheme ι S hp ho hn hℓ (Profile.family_shift F hq hp)
      (F.pair_motion G ho hp hspin hg S)) x hx

theorem pair_scalar (x : Config ι) (hx : x ∈ (separation ι).region)
    (v : ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf)) (i : ι) (c : A)
    (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n x (Function.update v i (c • y)) =
      c • Profile.markedKernel ι ℓ F.pairSection F.pairTransfer n x (Function.update v i y) := by
  have S := Profile.critical_solved hq hp (Arc.report_matches b D q) ho hs hk hf
  have ht := Profile.marked_scheme ι S hp ho hn hℓ (Profile.family_shift F hq hp)
    (F.pair_motion G ho hp hspin hg S)
  let _ := inducedGroup (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
  let _ := inducedSpace (A ⊗[ℝ] ↥(scalarLevel hμ hcf))
  let _ := inducedGroup A
  let _ := inducedSpace A
  exact Profile.many_scalar ht (fun _ r u => map_smul F.pairTransfer r u)
    (fun _ _ => rfl) (fun r u => map_smul (TensorProduct.AlgebraTensorModule.rid ℝ A A) r u)
    (fun _ r u => map_smul F.pairSection r u) x hx v i c y

end UniqueCFT.Report.Null.LevelFamily
end
