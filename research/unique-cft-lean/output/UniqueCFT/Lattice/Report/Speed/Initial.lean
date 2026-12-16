module

public import UniqueCFT.Lattice.Report.Speed.Calibration
public import UniqueCFT.Lattice.Report.Restart.Residual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! At a fixed box size the initial normalized gain has a finite
Lipschitz constant. The reference factors are compared relatively,
so no lower bound on their range in the block size is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Real
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s d n : ℕ} {W V : Allowed P s} {D : ℝ}

namespace Restart.Close

theorem reference_log_le (h : Close W V D) (hd : 0 < D)
    (hw : 0 < W.referenceGain n) (hv : 0 < V.referenceGain n) :
    log (W.referenceGain n) - log (V.referenceGain n) ≤ P.K / P.menu.low * D := by
  refine (log_gap_of_floor hw hv le_rfl (h.reference_dist hd hv le_rfl)).trans_eq ?_
  field_simp

theorem reference_log_dist (h : Close W V D) (hd : 0 < D)
    (hw : 0 < W.referenceGain n) (hv : 0 < V.referenceGain n) :
    dist (log (W.referenceGain n)) (log (V.referenceGain n)) ≤ P.K / P.menu.low * D := by
  have h' : Close V W D := by
    simpa only [Close,sub_sq_comm] using h
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨h.reference_log_le hd hw hv,h'.reference_log_le hd hv hw⟩

end Restart.Close

namespace Protocol.Certified

variable (H : P.Certified d n)
include H

theorem initial_ratio (a : P.menu.A) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s} (W V : Allowed P s) {D : ℝ}, 0 < D →
      |W.automatic d n a / W.referenceGain n| ≤ 2 →
      |V.automatic d n a / V.referenceGain n| ≤ 2 → Restart.Close W V D →
      (∀ i x b, |(W.conditional i x).mass b - (V.conditional i x).mass b| ≤ C*D) →
      |W.automatic d n a / W.referenceGain n - V.automatic d n a / V.referenceGain n| ≤ K*D := by
  let K := 2*((Report.buffer d n).card * (2 * (C/(P.menu.floor/2))) + P.K / P.menu.low)
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro s W V D hd hw hv h hq
  have hr := H.ready.positive s W
  have hr' := H.ready.positive s V
  have ha := H.pos.trans_le (H.range s W a).1
  have ha' := H.pos.trans_le (H.range s V a).1
  have hu (x) : dist (W.q a x) (V.q a x) ≤ 2*(C*D/(P.menu.floor/2)) := by
    rw [Real.dist_eq]
    exact Law.logRatio_gap _ _ (half_pos P.menu.pos) (W.conditional_lower 0 x)
      (V.conditional_lower 0 x) (hq 0 x) _ _
  have hl := Speed.log_dist_div ha ha' hr hr' (H.log_gain_dist hu a)
    (h.reference_log_dist hd hr hr')
  rw [← Real.dist_eq]
  refine (Speed.dist_of_log (div_pos ha hr) (div_pos ha' hr')
    ((le_abs_self _).trans hw) ((le_abs_self _).trans hv) hl).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_abs_self K) hd.le)
  unfold K
  ring

end Protocol.Certified
end UniqueCFT.Report
end
