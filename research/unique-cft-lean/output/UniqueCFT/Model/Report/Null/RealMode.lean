module

public import UniqueCFT.Model.Report.Null.Section
public import UniqueCFT.Model.Report.Null.Predict
public import UniqueCFT.Model.Report.Null.Dilate
public import UniqueCFT.Lattice.Report.Lift.Successor

/-! At a stationary physical report, all inputs to the real reduced
radial inverse come from the same law and the same block rule. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level predict)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)

include hs hk hf in
theorem stationary_input : encoded P μ K w a ∈ D.inputs := by
  obtain ⟨_,_,_,_,hm,_,hy⟩ := hs.successor hk hf
  exact (show IsClosed D.inputs from isClosed_closure).mem_of_tendsto
    (hm.tendsto_radial w a) (.of_forall fun j => subset_closure ⟨_,_,_,hy j,rfl⟩)

variable [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

include h hs hk hf in
theorem stationary_coordinate (hL : Local K R) (hr : R < 1/2)
    (e : ℝ) (f : ↥(localized P.menu.A)) :
    radialRead hμ hcf hL hr a e (coarse (stationary_input hs hk hf) f) =
      Real.exp (-Real.log (n:ℝ)*e) • radialRead hμ hcf hL hr a e f := by
  obtain ⟨_,_,_,_,hm,hY,hy⟩ := hs.successor hk hf
  exact coarse_coordinate hμ hcf h hL hr hf hm hY hy
    (hm.tendsto_radial w a) (stationary_input hs hk hf) e f

def realMode (hL : Local K R) (hr : R < 1/2) (hn : 1 < n) (d : ℝ) :
    Mode ℝ ↥(localized P.menu.A) ↥(rapidNull (kernel w (encoded P μ K w a)) a)
      ↥(level hcf.1 d) :=
  radialMode hμ hcf h hL hr (h.realized.lawful hL w a)
    (predict hL h.realized) (predict_coordinate hμ hcf h hL hr a)
    (coarse (stationary_input hs hk hf))
    (Real.log_pos (by exact_mod_cast hn : 1 < (n:ℝ)))
    (stationary_coordinate hμ hcf h hs hk hf hL hr) d

theorem realMode_section (hL : Local K R) (hr : R < 1/2) (hn : 1 < n) (d : ℝ) :
    (realMode hμ hcf h hs hk hf hL hr hn d).U = radialSection hμ hcf hL h.realized d := rfl

theorem realMode_value (hL : Local K R) (hr : R < 1/2) (hn : 1 < n) (d : ℝ) :
    (realMode hμ hcf h hs hk hf hL hr hn d).value = Real.exp (-Real.log (n:ℝ)*d) := rfl

end UniqueCFT.Report.Null
end
