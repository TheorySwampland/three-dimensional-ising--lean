module

public import UniqueCFT.Lattice.Report.Acceptance
public import UniqueCFT.Lattice.Report.Response.Block.Mass

/-! A single large block ratio suffices for arbitrarily many steps.
The integrated error at each step has a power term and a relative gain
term, without a sum over previous errors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Protocol

open Filter QFTModel.Ising3D
open Response.Block (absError eventual_margin)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} (P : Protocol ν p)

theorem error_bound :
    ∃ θ : ℝ, 0 < θ ∧ ∀ i : P.menu.I, ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s, ∀ W : Allowed P s,
      P.applicable (s*n) i → (P.menu.rule i).Fits n → ∀ t, 0 < t → t ≤ 2 * W.referenceGain n →
      W.error n i t ≤ C * ((n:ℝ)^(-θ) + |t / W.referenceGain n - 1|) := by
  obtain ⟨θ, hθ, h⟩ := P.window_error
  refine ⟨θ, hθ, ?_⟩
  intro i
  let F := P.menu.rule i
  choose C hc hu using fun j => h _ (P.radius_lt i) (F.test j)
    ((F.interior j).2.trans Metric.ball_subset_closedBall)
  let L := fun b => ((F.regular b).1.choose : ℝ)
  have hL (b : P.menu.A) : 0 ≤ L b := (F.regular b).1.choose.property
  have hsum : 0 ≤ ∑ b, L b * ∑ j, C j :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hL b) (Finset.sum_nonneg fun j _ => (hc j).le)
  refine ⟨1 + ∑ b, L b * ∑ j, C j, add_pos_of_pos_of_nonneg one_pos hsum, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventual_margin (P.radius_lt i),
    eventually_all.mpr hu] with n hn hr hh s W hi hf t ht ht'
  let e := (n:ℝ)^(-θ) + |t / W.referenceGain n - 1|
  have he : 0 ≤ e := by unfold e; positivity
  have hw : (∑ j, absError ν p s n W.copies P.menu.mark (F.test j) t) ≤ (∑ j, C j) * e := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hh j s W t ht ht'
  rw [W.error_sum hi hf]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one : (∑ b, L b * ∑ j, C j) ≤ _) he)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun b _ =>
    (W.mass_error i t b hn hr).trans ((mul_le_mul_of_nonneg_left hw (hL b)).trans_eq
      (mul_assoc _ _ _).symm)

theorem eventually_ready : ∃ δ > 0, ∀ᶠ n in atTop, P.Ready n δ := by
  obtain ⟨θ, hθ, h⟩ := P.error_bound
  exact P.eventually_ready_of_bound hθ h

end UniqueCFT.Report.Protocol
end
