module

public import StressTensor.RadialAnalytic.Main
import Mathlib.Tactic.Linarith

/-! Translation from the center to an arbitrary interior point of the
open unit ball. -/

@[expose] public section
noncomputable section
namespace StressTensor.RadialAnalytic

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {c : Point 2} {m : Space μ}

def offset (c : Point 2) (r : ℝ) (z : Point 2) := r⁻¹ • (z-c)

theorem offset_center (c : Point 2) (r : ℝ) : offset c r c = 0 := by simp [offset]

theorem offset_eq (c : Point 2) (hr : 0 < r) (z : Point 2) : c + r • offset c r z = z := by
  rw [offset,smul_inv_smul₀ hr.ne',add_sub_cancel]

theorem offset_analytic (c : Point 2) (r : ℝ) : AnalyticAt ℝ (offset c r) c :=
  (analyticAt_const (v := r⁻¹)).fun_smul (analyticAt_id.sub (analyticAt_const (v := c)))

theorem fieldAt_offset (hm : Mode hcf.1 d m) (c : Point 2) (r : ℝ) :
    AnalyticAt ℝ (fun z => fieldAt hμ hcf.1 d m (offset c r z)) c :=
  (fieldAt_analytic hμ hcf hm).comp_of_eq (offset_analytic c r) (offset_center c r)

theorem fieldAt_analytic_inside (hm : Mode hcf.1 d m) (hc : radius c < 1) :
    AnalyticAt ℝ (fieldAt hμ hcf.1 d m) c := by
  have hr := sub_pos.mpr hc
  have h : AnalyticAt ℝ (fun z => fieldAt hμ hcf.1 d m (c + (1-radius c) • z)) 0 :=
    embedded hμ hcf hm (u := fun z : Point 2 => z) continuousAt_id
      (by simp [radius_is_norm]) (fieldAt_analytic hμ hcf hm) hr
      (c := c) (by linarith)
  have he := h.fun_comp_of_eq (offset_analytic c (1-radius c)) (offset_center c (1-radius c))
  simp only [offset_eq c hr] at he
  exact he

end StressTensor.RadialAnalytic
end
