module

public import UniqueCFT.Entropy.Inner.Arm
import Mathlib.Tactic.Linarith

/-! The discarded mask is itself a valid angular weight. Its long-arm
reading is monotone, so a single unit-length cost controls all smaller
lengths before the time convolution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

variable {S : Finset Site → ℝ} {m : ℝ → ℂ → ℝ} {c ε r u v : ℝ}

/-- Arm argument order for a relative front length and a relative
back length. -/
def relativeContact (S : Finset Site → ℝ) (r : ℝ) (m : ℂ → ℝ) (a b : ℝ) :=
  weightedContact S r (b*r) (a*r) m

theorem Mask.complement (hm : Mask m ε) : Mask (fun t z => 1 - m t z) 1 := by
  refine ⟨measurable_const.sub hm.measurable,
    fun r z => sub_nonneg.mpr (hm.le_one r z), fun r z => sub_le_self _ (hm.nonneg r z), ?_⟩
  intro t ht z hz
  rw [sub_sub_cancel]
  exact (mul_le_of_le_one_right (div_nonneg (chord_pos hz).le ht.le)
    (hm.le_one t z)).trans ((div_le_one ht).mpr (chord_le hz))

theorem weightedContact_split (hb : SiteBound S c) (hm : Mask m ε) (r u v : ℝ) :
    weightedContact S r u v (m r) + weightedContact S r u v (fun z => 1 - m r z) =
      contact S r u v := by
  rw [← weightedContact_one, weightedContact, weightedContact, weightedContact,
    ← integral_add (integrable_capReading hb (window_wing _ _ _) _ _
      (hm.at_radius _) (hm.abs_le_one _))
      (integrable_capReading hb (window_wing _ _ _) _ _
        (hm.complement.at_radius _) (hm.complement.abs_le_one _))]
  exact integral_congr_ae (.of_forall fun ω => (capReading_split S _ r v _ ω).symm)

theorem armLimit_split (h : StripEntropy S c) (hr : 0 < r) (hm : Mask m ε)
    (ht : ∀ (u : ℝ) (z : ℂ), m r ((u : ℂ) + z) = m r z) (hu : 0 ≤ u) :
    armLimit (relativeContact S r (m r)) u +
      armLimit (relativeContact S r (fun z => 1 - m r z)) u = excess S r (u*r) := by
  have hp := (relative_armLaw h hr hm ht).tendsto_limit hu
  have hn := (relative_armLaw h hr hm.complement (by simp [ht])).tendsto_limit hu
  have hu' := mul_nonneg hu hr.le
  have hlim := ((h.straightSweep hr).long_arm _ hu').comp
    (tendsto_id.atTop_mul_const hr : Tendsto (fun x : ℝ => x*r) atTop atTop)
  apply tendsto_nhds_unique (hp.add hn)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  have ha' := mul_nonneg ha hr.le
  change contact S r (u*r) (a*r) = _ + _
  rw [weightedContact_split h.site hm, contact_eq_defect h.translate r hu' ha',
    contact_eq_defect h.translate r ha' hu', add_comm (u*r), add_comm (excess S r (u*r))]

/-- Cost of the short unmasked secant compared with a masked initial
slope. The error uses only the loss at unit relative length. -/
theorem excess_le_masked (h : StripEntropy S c) (hr : 0 < r) (hm : Mask m ε)
    (ht : ∀ (u : ℝ) (z : ℂ), m r ((u : ℂ) + z) = m r z)
    (hv : 0 < v) (hv' : v ≤ 1) :
    excess S r (v*r) ≤ v * armSlope (relativeContact S r (m r)) +
      (excess S r r - armLimit (relativeContact S r (m r)) 1) := by
  have hp := (relative_armLaw h hr hm ht).ratio_le_slope hv
  rw [div_le_iff₀ hv, mul_comm] at hp
  have hn := (relative_armLaw h hr hm.complement (by simp [ht])).limit_mono
    hv.le zero_le_one hv'
  have he := armLimit_split h hr hm ht zero_le_one
  rw [one_mul] at he
  rw [← armLimit_split h hr hm ht hv.le, ← he, add_sub_cancel_left]
  exact add_le_add hp hn

end UniqueCFT.Entropy.Sweep.Inner
end
