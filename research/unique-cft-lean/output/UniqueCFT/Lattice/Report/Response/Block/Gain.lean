module

public import UniqueCFT.Lattice.Report.Response.Block.Absolute
public import UniqueCFT.Lattice.Report.Response.Block.Allowed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The prediction is stable under a change of the common gain.
The error separates the discretization power and the relative
calibration error, uniformly over the previous admissible rule. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Response
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest}

theorem Protocol.window_error (P : Protocol ν p) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ r : ℝ, r < 1/2 → ∀ f : RealTest, tsupport ⇑f ⊆ Metric.closedBall 0 r →
      ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s,
        ∀ t : ℝ, 0 < t → t ≤ 2 * W.referenceGain n →
          Block.absError ν p s n W.copies P.menu.mark f t ≤
            C * ((n:ℝ)^(-θ) + |t / W.referenceGain n - 1|) := by
  obtain ⟨θ,hθ,h⟩ := P.window_square
  refine ⟨θ/2,half_pos hθ,?_⟩
  intro r hr f hf
  obtain ⟨C,hc,ht⟩ := h r hr f hf
  obtain ⟨B,hb,hu⟩ := Block.target_bound ν p hr hf
  refine ⟨2 * Real.sqrt C + B, by positivity, ?_⟩
  filter_upwards [ht,hu,Block.eventual_margin hr,eventually_gt_atTop 0] with n he ha hm hn
  intro s W t hp hs
  obtain ⟨hg,hg'⟩ := he s W
  have hh : C * (n:ℝ)^(-θ) = (Real.sqrt C * (n:ℝ)^(-(θ/2)))^2 := by
    rw [mul_pow,Real.sq_sqrt hc.le,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show -(θ/2) * ((2:ℕ):ℝ) = -θ by push_cast; ring]
  have hl := Block.abs_of_square W.pos hn hm hf (by positivity)
    (hg'.trans_eq hh)
  apply (Block.abs_change (ν := ν) (p := p) W.pos hn hm hf hg hp hs W.copies P.menu.mark).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (ha s W.pos) (abs_nonneg _))).trans
  rw [mul_add,← mul_assoc,mul_comm _ B]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg _))

end UniqueCFT.Report
end
