module

public import UniqueCFT.Model.Report.Analytic
public import UniqueCFT.Selection.ChartNearby
public import UniqueCFT.Selection.ChartTransfer
public import UniqueCFT.Analysis.Rigidity.CenterLift

/-! Passing from the analytic slice to the physical compact map.
The radius comparison uses the actual compact domain. The strong
coordinate map only needs one Lipschitz bound, towards radial states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.AnalyticChart

open Filter QFTModel.Ising3D Selection Rigidity
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter} {q : Space P.menu.A}
    (H : AnalyticChart D B q)

set_option synthInstance.maxHeartbeats 100000

def germ (hq : q ∈ B.domain) (hf : B.step q = q)
    (S : Scaling.Split (fderiv ℝ H.R H.x)) : Germ H.R H.x :=
  ⟨_,S,H.fixed hq hf,H.derivative,
    (H.analytic.contDiffAt (n := 1)).hasStrictFDerivAt_fderiv one_ne_zero⟩

theorem energy (he : EnergyAt (H.K ∩ H.J ⁻¹' B.domain) H.R H.x) :
    EnergyAt B.domain B.step q := by
  have ht := he.embedded H.injective H.compact H.cover H.agree
  rwa [H.point] at ht

theorem isolated (h : Isolated (H.K ∩ H.J ⁻¹' B.domain) H.R H.x) :
    Isolated B.domain B.step q := by
  have hl := eventually_embedded H.injective H.compact (h.and H.agree)
  rw [H.point] at hl
  filter_upwards [hl] with y hy hD hf
  obtain ⟨z,hz,rfl⟩ := H.cover hD
  obtain ⟨hi,ha⟩ := hy z hz rfl
  have he := hi ⟨hz,hD⟩ (H.injective ((ha hz hD).2.trans hf))
  exact (congrArg H.J he).trans H.point

theorem center (M : Germ H.R H.x) (C : Center M.drift) :
    EnergyAt B.domain B.step q :=
  H.energy (M.energy C (.of_forall fun _ _ => rfl))

theorem rank_one (M : Germ H.R H.x) (h : Module.finrank ℝ M.Base ≤ 1) :
    EnergyAt B.domain B.step q ∨ Isolated B.domain B.step q :=
  (M.rank_one (.of_forall fun _ _ => rfl) h (M.analytic_drift H.analytic)).imp H.energy H.isolated

theorem near (M : Germ H.R H.x)
    {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ} (h : Relative G M.drift) :
    ∀ᶠ u in 𝓝 H.x, u ∈ H.K → H.J u ∈ B.domain → B.step (H.J u) = H.J u →
      LocalContraction (fun z => ‖M.shifted u z‖) → EnergyAt B.domain B.step (H.J u) := by
  have h' := M.near_contraction (D := H.K ∩ H.J ⁻¹' B.domain) (U := H.R)
    h (.of_forall fun _ _ => rfl)
  filter_upwards [eventually_eventually_nhds.mpr H.agree,h'] with u ha he hu hv hf hc
  have hfix := H.injective ((ha.self_of_nhds hu hv).2.trans hf)
  exact (he hfix hc).embedded H.injective H.compact H.cover ha

theorem near_reciprocal (M : Germ H.R H.x)
    {F : M.Base → H.E →L[ℝ] H.E →L[ℝ] ℝ} (h : M.Reciprocal F) :
    ∀ᶠ u in 𝓝 H.x, u ∈ H.K → H.J u ∈ B.domain → B.step (H.J u) = H.J u →
      LocalContraction (fun z => ‖M.shifted u z‖) → EnergyAt B.domain B.step (H.J u) :=
  H.near M (M.relative H.analytic h)

end UniqueCFT.Report.Radial.AnalyticChart
end
