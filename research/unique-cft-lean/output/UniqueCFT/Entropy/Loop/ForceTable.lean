module

public import UniqueCFT.Entropy.Loop.ForceCost
public import UniqueCFT.Entropy.Loop.ForceHalfDisk
import Mathlib.Tactic.Linarith

/-! A large-height averaged comparison pays for all smaller heights.
The sample may mix radii and angles arbitrarily. Only its pushforward
to the height and horizontal span appears in the bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Step

open Set Real Filter MeasureTheory

def logarithm (D : ℝ) := 1 + log (2 + D)

def remainder (S : Finset Site → ℝ) (τ : ℝ) (z : ℝ × ℝ) :=
  cost S τ z.1 - 2 * truncation S z.1 z.2

/-- Data of a slowly growing height comparison. Both the length and
the error conditions are checked before any use of a step-cost bound. -/
def LargeHeights (S : Finset Site → ℝ) (τ : ℝ) : Prop :=
  ∃ A, 0 ≤ A ∧ ∀ᶠ D in atTop, ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    (∀ᵐ z ∂μ, D ≤ z.1 ∧ 0 ≤ z.2 ∧ logarithm z.2 ≤ A * logarithm D) ∧
    Integrable (remainder S τ) μ ∧
    (∫ z, remainder S τ z ∂μ) ≤ A * logarithm D

variable {S : Finset Site → ℝ} {θ : ℕ → ℝ} {M A K D τ η : ℝ}

theorem one_le_logarithm (hD : 0 < D) : 1 ≤ logarithm D :=
  le_add_of_nonneg_right (log_nonneg (by linarith))

theorem averaged (h : Torque S θ τ) (hs : Submodular S) (hb : SiteBound S M)
    (hk : 0 ≤ K) (hq : HalfBound S K) (ha : 0 ≤ A) (hD : 0 < D)
    {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hz : ∀ᵐ z ∂μ, D ≤ z.1 ∧ 0 ≤ z.2 ∧ logarithm z.2 ≤ A * logarithm D)
    (hi : Integrable (remainder S τ) μ) (hu : (∫ z, remainder S τ z ∂μ) ≤ A * logarithm D) :
    cost S τ D ≤ (A + 2 * K * A ^ 2) * logarithm D ^ 2 := by
  let B := 2 * K * (A * logarithm D) ^ 2
  have hl : (∫ _ : ℝ × ℝ, cost S τ D - B ∂μ) ≤ ∫ z, remainder S τ z ∂μ := by
    apply integral_mono_ae (integrable_const _) hi
    filter_upwards [hz] with z hz'
    have hc := h.cost_mono hs hb (show D ∈ Ioi 0 from hD) (hD.trans_le hz'.1) hz'.1
    have hq' : truncation S z.1 z.2 ≤ K * logarithm z.2 ^ 2 :=
      hq.truncation_le hs hb hk z.1 hz'.2.1
    have hp : 0 ≤ logarithm z.2 :=
      add_nonneg zero_le_one (log_nonneg (by linarith only [hz'.2.1]))
    exact sub_le_sub hc (by
      unfold B
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hq'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp hz'.2.2 2) hk)) two_pos.le)
  rw [integral_const, probReal_univ, one_smul] at hl
  have ht := mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_logarithm hD)
    (show (2 : ℕ) ≠ 0 by decide)) ha
  unfold B at hl
  linarith only [hl,hu,ht]

theorem LargeHeights.bound (hl : LargeHeights S τ) (h : Torque S θ τ)
    (hs : Submodular S) (hb : SiteBound S M) (hk : 0 ≤ K) (hq : HalfBound S K) :
    ∃ C, 0 ≤ C ∧ ∀ D, 0 < D → cost S τ D ≤ C * (1 + log (2 + D)) ^ 2 := by
  obtain ⟨A,ha,hA⟩ := hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hA.and (eventually_gt_atTop 0))
  have hn := (hN N le_rfl).2
  have hc := h.cost_nonneg hs hb hn
  refine ⟨max (cost S τ N) (A + 2 * K * A ^ 2), hc.trans (le_max_left _ _), fun D hD => ?_⟩
  rcases le_total D N with hDN | hND
  · apply (h.cost_mono hs hb hD hn hDN).trans
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (hc.trans (le_max_left _ _))
      (one_le_pow₀ (one_le_logarithm hD)))
  · obtain ⟨μ,hμ,hz,hi,hu⟩ := (hN D hND).1
    exact (averaged h hs hb hk hq ha hD hz hi hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem LargeHeights.control (hl : LargeHeights S τ) (h : Torque S θ τ)
    (hs : Submodular S) (hb : SiteBound S M) (hk : 0 ≤ K) (hq : HalfBound S K)
    (ha : Shoulder.Translation S η) (ht : Shoulder.ContactTorque S η) :
    ∃ C, ForceControl (Shoulder.force S) η C := by
  obtain ⟨C,hc,hu⟩ := hl.bound h hs hb hk hq
  exact ⟨C,ht.control ha h hs hb hc hu⟩

end UniqueCFT.Entropy.Sweep.Step
end
