module

public import UniqueCFT.Model.Report.Null.PairProjection
public import UniqueCFT.Lattice.Report.Profile.PairMap
public import UniqueCFT.Lattice.Report.Arc.MeanProject
public import UniqueCFT.Lattice.Report.Arc.ReportDot

/-! Pairings computed using two stationary physical readings agree
after projection. The common first moment follows from uniqueness at
the source algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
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
    {q : A ⊗[ℝ] Space P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    {B : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {c : Base B}
    (d : Arc.Differential A B)
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn c (d.project.toLinearMap.rTensor _ q)
      (Arc.report c D (d.project.toLinearMap.rTensor _ q)))
    {φ ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {ℓ' : Arc.Local B P.menu.A →ₗ[B] B}

theorem pair_project
    (hm : (G.marker 3).M = d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A))
      (F.marker 3).M)
    (hc : (G.marker 3).C = d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3))
      (F.marker 3).C)
    (S : Arc.Posterior.Solved w a q (Arc.report b D q))
    (hu : Arc.UniqueStationary (Arc.Posterior.reverse w a q (Arc.report b D q)))
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q)) φ ψ ℓ)
    (hℓ' : StationaryLaw c w a (d.project.toLinearMap.rTensor _ q)
      (Arc.Posterior.reverse w a (d.project.toLinearMap.rTensor _ q)
        (Arc.report c D (d.project.toLinearMap.rTensor _ q))) φ ψ ℓ')
    {H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A} {H' : (B ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[B] (B ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[B] B}
    (hH : Profile.PairLimit ℓ F.pairSection F.pairTransfer n Profile.unitPoint H)
    (hH' : Profile.PairLimit ℓ' G.pairSection G.pairTransfer n Profile.unitPoint H')
    (u v : (A ⊗[ℝ] ↥(scalarLevel hμ hcf))) :
    d.project (H u v) = H' ((d.project.toLinearMap.rTensor ↥(scalarLevel hμ hcf)) u) ((d.project.toLinearMap.rTensor ↥(scalarLevel hμ hcf)) v) := by
  have ht : ∀ x, d.project (ℓ x) = ℓ' (d.project.toLinearMap.rTensor _ x) := by
    rw [← Arc.report_project_eq b c d.project D q] at hℓ'
    exact S.project_mean d.project hℓ hℓ' hu
  exact hH.map hH' d.project (d.project.toLinearMap.rTensor ↥(scalarLevel hμ hcf)) ht (F.pairSection_project d G hm)
    (F.pairTransfer_project d G hc) u v

end UniqueCFT.Report.Null.LevelFamily
end
