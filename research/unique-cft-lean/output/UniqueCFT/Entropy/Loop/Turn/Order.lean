module

public import UniqueCFT.Entropy.Loop.Turn.Graph
public import UniqueCFT.Entropy.Repair.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At fixed opening either radius can be shortened to give an
upper comparison for the contact force. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real MeasureTheory TwoSided

variable {s u r β θ η M : ℝ} {S : Finset Site → ℝ}

theorem abscissa_increasing (hβ : β ∈ Ioo 0 π) (hrs : r ≤ s) {y : ℝ} (hy : 0 < y) :
    abscissa r β y ≤ abscissa s β y := by
  have hp := tan_pos_of_pos_of_lt_pi_div_two (half_pos hβ.1)
    (show β/2 < π/2 by linarith only [hβ.2])
  obtain ⟨v,hv,he⟩ := reach_attained s hy hp
  rw [abscissa,abscissa,he]
  apply (reach_le_tangent r hy hv).trans
  rw [tangent,tangent]
  exact div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left hrs two_pos.le) le_rfl) (sq_nonneg _)) _)
    (mul_pos two_pos hv.1).le

theorem added_antitone (hr : 0 < r) (hβ : β ∈ Ioo 0 π) (hrs : r ≤ s) :
    added s β ⊆ added r β := by
  rintro z ⟨hz,hz'⟩
  refine ⟨hz,?_⟩
  rcases hz.eq_or_lt with he|he
  · have hzero {q : ℝ} (hq : 0 < q) : abscissa q β 0 = 0 := by
      unfold abscissa reach
      rw [ite_eq_left (by rw [sub_zero]; positivity : 0 ≤ (2*q-0)*tan (β/2)^2)]
      simp
    rw [←he,hzero (hr.trans_le hrs)] at hz'
    rw [←he,hzero hr]
    exact hz'
  exact (abscissa_increasing hβ hrs he).trans_lt hz'

theorem force_order (h : StripEntropy S M) (hg : Balance S η) (hu : 0 < u)
    (hr : 0 < r) (hrs : r ≤ s) (hβ : β ∈ Ioc 0 η) (hθ : θ ∈ Ioc 0 η) (hle : β ≤ θ) :
    force S s u β ≤ force S r u θ := by
  have hs := hr.trans_le hrs
  apply (hg.mono h.submod h.site hs hu hβ hθ hle).trans
  rw [hg.symmetric hs hu hθ,hg.symmetric hr hu hθ,force,force]
  apply integral_mono (hg.integrable_left h.submod h.site hu hs hθ hθ)
    (hg.integrable_left h.submod h.site hu hr hθ hθ)
  exact fun _ => sub_le_sub_left (pressure_antitone h.submod h.site
    (joint_measurableSet _ _ _ _) (joint_measurableSet _ _ _ _)
    (union_subset_union Subset.rfl (added_antitone hr ⟨hθ.1,hθ.2.trans_lt hg.angle⟩ hrs)) _) _

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
