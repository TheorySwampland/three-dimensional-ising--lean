module

public import UniqueCFT.Model.Report.TrialTrace
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Physical Taylor coefficients of every order are the same limits
as the polymer coefficients. The estimates concern individual tuples
of directions and use only the error on the real ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace.Fit

open Filter Set Metric QFTModel.Ising3D NormalFamily
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {r s C δ τ : ℝ} [Fact (1 < r)] [Fact (1 < s)]
    {x : RealSpace P.menu.A r} {Q : ℕ → Space P.menu.A r → Space P.menu.A s}
    {hr : w.value < r} {hs : r < s} (h : Fit D hr hs x Q δ C τ)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

include h

theorem strong_trace (b : Site → P.menu.A) :
    Traced embed x (fun j => read r b ∘ trial hs.le (Q j)) := by
  intro ρ hρ hρ'
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').eventually_le_const
    h.radius,compare_exp hρ.le hρ' C] with j hj hu
  have hm : C ≤ (ρ^j)⁻¹ := by
    rw [one_pow] at hu
    rw [← one_div,le_div_iff₀ (pow_pos hρ j)]
    exact hu.le
  refine ⟨Space.read s b ∘ Q j,?_,?_,?_⟩
  · exact (Space.read s b).comp_analyticOnNhd ((h.analytic j).mono (ball_subset_ball hj))
  · intro z hz
    exact (Space.read_le _ _).trans ((h.bound j z (ball_subset_ball hj hz)).trans hm)
  intro y _
  rfl

theorem small (b : Site → P.menu.A) :
    SmallTrace x (fun j => read r b ∘ trial hs.le (Q j) -
      D.trial (8*j) b ∘ embedding a w hr) := by
  obtain ⟨η,hη,hη'⟩ := exists_between h.lt
  refine ⟨η,h.nonneg.trans_lt hη,hη',fun ρ hρ hρ' => ?_⟩
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').eventually_le_const
    h.radius,h.error,compare_exp h.nonneg hη C] with j hj he hsmall y hy
  have hh := he y (ball_subset_ball hj hy) b
  rw [radial_read] at hh
  exact hh.trans hsmall.le

theorem analytic_trial (j : ℕ) : AnalyticAt ℝ (trial hs.le (Q j)) x := by
  have hh : AnalyticAt ℂ (Space.restrict hs.le ∘ Q j) (embed x) :=
    (Space.restrict hs.le).comp_analyticOnNhd (h.analytic j) _ (mem_ball_self h.radius)
  exact (re.analyticAt _).comp (hh.restrictScalars.comp (embed.analyticAt x))

theorem jet_gap (m : ℕ) (v : Fin m → RealSpace P.menu.A r) (b : Site → P.menu.A) :
    Tendsto (fun j => read r b (iteratedFDeriv ℝ m (trial hs.le (Q j)) x v) -
      iteratedFDeriv ℝ m (D.trial (8*j) b) (embedding a w hr x)
        (fun i => embedding a w hr (v i))) atTop (𝓝 0) := by
  refine ((h.small b).jet_difference norm_embed (h.strong_trace b)
    (h.physical_trace b) m v).congr fun j => ?_
  have ha : ContDiff ℝ m (D.trial (8*j) b) :=
    contDiff_iff_contDiffAt.mpr fun u => (D.trial_analytic _ _ u).contDiffAt
  rw [(read r b).iteratedFDeriv_comp_left ((h.analytic_trial j).contDiffAt (n := m)) le_rfl,
    (embedding a w hr).iteratedFDeriv_comp_right ha x le_rfl]
  rfl

end UniqueCFT.Report.Polymer.RealSpace.Fit
end
