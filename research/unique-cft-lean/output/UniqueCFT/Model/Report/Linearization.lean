module

public import UniqueCFT.Model.Report.JetChart
public import UniqueCFT.Model.Report.Split

/-! The same calibrated tangent supplies the real analytic derivatives
and the physical expansion by radial modes. The center injects into
the quotient of instrument directions with a quantitative lower bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter QFTModel.Ising3D Selection Rigidity
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V}

structure Linearization (D : Step P n w a) (C : Chart P n w a D.slot g V)
    (x : LawProfile) where
  state : Physical D C x
  spectral : state.Spectral
  chart : JetChart D (C.asBlock state.active) state.code
  germ : Germ chart.R chart.x

namespace Linearization

theorem exists_of_chart {R : Physical D C x} (hs : R.Spectral)
    (H : JetChart D (C.asBlock R.active) R.code) :
    Nonempty (Linearization D C x) := by
  obtain ⟨M,_,_,_⟩ := hs.analytic_germ H.toAnalyticChart
  exact ⟨⟨R,hs,H,M⟩⟩

variable (L : Linearization D C x)

theorem derivative : L.germ.A = fderiv ℝ L.chart.R L.chart.x :=
  L.germ.derivative.hasFDerivAt.fderiv.symm

def observation : L.germ.Base →L[ℝ] Projection.Target L.state.fixed w a :=
  L.state.observed L.chart.toAnalyticChart L.germ

theorem injective : Function.Injective L.observation :=
  L.state.injective_observed _ L.spectral.transfer L.spectral.contract _

theorem bound : ∃ c > (0:ℝ), ∀ v : L.germ.Base,
    ‖v‖ ≤ c*‖Projection.observe L.state.fixed w a (L.chart.J v)‖ :=
  L.state.observed_bound _ L.spectral.transfer L.spectral.contract _

theorem relative {B : L.germ.Base → L.chart.E →L[ℝ] L.chart.E →L[ℝ] ℝ}
    (h : L.germ.Reciprocal B) : Relative (L.germ.pairing B) L.germ.drift :=
  L.germ.relative L.chart.analytic h

theorem energy (H : Center L.germ.drift) : EnergyAt C.block.domain C.block.step L.state.code :=
  L.chart.toAnalyticChart.center L.germ H

end Linearization
end UniqueCFT.Report.Radial
end
