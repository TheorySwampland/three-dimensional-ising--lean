module

public import UniqueCFT.Model.Report.Null.CoarsePair
public import UniqueCFT.Model.Report.Null.Word

/-! The stationary physical block map acts on every radial reading by
the exact dilation eigenvalue. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (move sumSeries)
open _root_.UniqueCFT.Report.Radial (Step Space Weight)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    {D : Step P n w a} {u : Space P.menu.A}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {K : Kernel P.menu.A} {R Δ : ℝ}

theorem coarse_coordinate (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P D.slot μ n D.positive Δ K)
    (hL : Local K R) (hr : R < 1/2) (stable : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hm : Mixed s W μ K) (hY : Mixed (fun j => s j*n) Y μ K)
    (hstep : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u)) (hi : u ∈ D.inputs)
    (e : ℝ) (f : ↥(localized P.menu.A)) :
    radialRead hμ hcf hL hr a e (coarse hi f) =
      Real.exp (-Real.log (n:ℝ)*e) • radialRead hμ hcf hL hr a e f :=
  coarse_of_word hμ hcf h hL hr hm hstep hu hi
    (fun _ _ hφ _ hd x => word hμ hcf hm hY hL hstep hu stable hφ hd x) e f

end UniqueCFT.Report.Null
end
