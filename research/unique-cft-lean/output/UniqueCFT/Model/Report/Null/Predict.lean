module

public import UniqueCFT.Model.Report.Null.Bridge
public import UniqueCFT.Model.Report.Projection.RapidPair

/-! Conditional prediction is a right inverse to the actual
alphabet-to-sphere reading simultaneously on all levels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient boundedSeries sumSeries localSpace inside outside packetRadius)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {K : Kernel P.menu.A} {R Δ A B r : ℝ} {k : ℕ} {S : Finset Site}

open _root_.UniqueCFT.Radial (predict predict_pair)

theorem predict_coordinate (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    (hr : R < 1/2) (a : P.menu.A) (e : ℝ) (u : boundedSeries μ) :
    radialRead hμ hcf hL hr a e (predict hL h.realized u) =
      _root_.UniqueCFT.Radial.reading hcf.1 e (sumSeries hμ hcf u) := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  let f := predict hL h.realized u
  have hf := integrable_reading (table μ hL) (localized_continuous f.property)
  refine pair_coordinate hμ hcf h hL hr a f u ?_ e
  intro B _ d
  refine ⟨0,le_rfl,.of_forall fun k G _ _ => ?_⟩
  have he := finite_transfer hL a hf (reads_mean μ K (box (4*k)) G)
    (predict_pair hμ hcf hL h.realized u (box (4*k)))
  rw [he,sub_self,abs_zero,mul_zero]

end UniqueCFT.Report.Null
end
