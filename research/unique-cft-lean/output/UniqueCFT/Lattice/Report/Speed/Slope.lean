module

public import UniqueCFT.Lattice.Report.Speed.Decay
import Mathlib.Tactic.Linarith

/-! Exponentially Cauchy derivatives of the analytic block trials.
Uniform over all true steps with this slot and analytic calibration.
The rate leaves room for the exponential weights of the output. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open Filter QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}

set_option synthInstance.maxHeartbeats 100000 in
theorem slope_uniform (D : Step P n w a) (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1) :
    ∃ r : ℝ, 0 < r ∧ w.value^8 * r < 1 ∧ ∀ᶠ j : ℕ in atTop,
      ∀ {s : ℕ} {W : Allowed P s} {Y : Allowed P (s*n)}, D.Realized W Y →
        ∀ x : Site → P.menu.A,
        ‖fderiv ℝ (D.trial (8*(j+1)) x) (W.radial w a) -
          fderiv ℝ (D.trial (8*j) x) (W.radial w a)‖ ≤ r^j := by
  obtain ⟨C,hC,h⟩ := D.logLetter_bound
  let B := max C (4*w.cost)
  have hb : 0 < B := (mul_pos (by norm_num : (0:ℝ) < 4) w.cost_pos).trans_le (le_max_right _ _)
  obtain ⟨r,hr,hr',hb'⟩ := bill_uniform P w D.positive hw B hb.le
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [hb',eventually_ge_atTop 1] with j hj hj'
  intro s W Y hy x
  exact (hy.slope_dist hn hj' (by omega : 8*j ≤ 8*(j+1)) hb (le_max_right _ _)
    (fun z b => (h z b).mono (le_max_left _ _)) x).trans hj

end UniqueCFT.Report.Radial.Step
end
