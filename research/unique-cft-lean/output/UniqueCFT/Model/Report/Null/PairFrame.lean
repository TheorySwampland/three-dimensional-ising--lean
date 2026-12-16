module

public import UniqueCFT.Model.Report.Null.PairFamily
public import UniqueCFT.Model.Report.Profile.FrameTransfer
public import UniqueCFT.Model.Report.Profile.Shift

/-! The inclusion of the scalar energy-three sector into the full
frame intertwines both the transfer and its inverse at every level
of discrete normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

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

def scalarFrame (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (A : Type) [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] :
    A ⊗[ℝ] ↥(scalarLevel hμ hcf) →ₗ[ℝ] Frame A hμ hcf 3 :=
  (Frame.coord A hμ hcf 3).symm.toLinearMap.comp
    ((levelInclude hμ hcf A 3).restrictScalars ℝ)

theorem scalarFrame_coord (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Frame.coord A hμ hcf 3 (scalarFrame hμ hcf A v) = levelInclude hμ hcf A 3 v := rfl

namespace LevelFamily

theorem pair_input (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Frame.input F 3 (scalarFrame hμ hcf A v) = F.pairSection v := rfl

include hq hp ho hspin hg

theorem pair_transfer (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    Frame.transfer F 3 (scalarFrame hμ hcf A v) = scalarFrame hμ hcf A (F.pairTransfer v) := by
  have S := critical_solved hq hp (Arc.report_matches b D q) ho hs hk hf
  apply (Frame.coord A hμ hcf 3).injective
  rw [Frame.transfer_apply,scalarFrame_coord,scalarFrame_coord]
  exact (PairMarker.included_C hμ hcf h hs hk hf hL hr hn (F.marker 3)
    (F.normalized 3) G ho (F.invisible 3) (F.reverse 3) hp hspin hg S v).symm

theorem pair_inverse (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    (Frame.transfer F 3).symm (scalarFrame hμ hcf A v) =
      scalarFrame hμ hcf A (F.pairTransfer.symm v) := by
  apply (Frame.transfer F 3).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,F.pair_transfer G hq hp ho hspin hg,
    LinearEquiv.apply_symm_apply]

theorem pair_inverse_pow (k : ℕ) (v : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    ((Frame.transfer F 3).symm.toContinuousLinearMap^k) (scalarFrame hμ hcf A v) =
      scalarFrame hμ hcf A ((F.pairTransfer.symm.toLinearMap^k) v) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ',pow_succ' F.pairTransfer.symm.toLinearMap,mul_apply_eq_comp,
      mul_apply_eq_comp,ih]
    exact F.pair_inverse G hq hp ho hspin hg _

end LevelFamily
end UniqueCFT.Report.Null
end
