module

public import UniqueCFT.Entropy.SweepUpper
public import UniqueCFT.Entropy.SweepContinuity
public import UniqueCFT.Entropy.Strip.Rate
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp disk and straight-sweep identities at every positive radius.
The root average is continuous, so the conclusions are uniform in the
choice of radius, even along radius sequences depending on the lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter
open scoped Topology Interval Real
variable {S : Finset Site → ℝ} {b C d r x y : ℝ}

/-- Disk entropy after subtracting the exact perimeter coefficient. -/
def diskRemainder (S : Finset Site → ℝ) (r : ℝ) :=
  diskCost S r - π * stripCeiling S * r

namespace StripEntropy

theorem straightSweep (h : StripEntropy S b) (hr : 0 < r) : StraightSweep S r :=
  straightSweep_of_continuousAt h.submod h.translate h.nonneg h.site hr
    (rootMean_continuousAt h.site hr)

theorem stripRate_continuousAt (h : StripEntropy S b) (hr : 0 < r) :
    ContinuousAt (stripRate S) r :=
  isOpen_Ioi.continuousOn_iff.mp
    ((stripRate_concave h.submod h.translate h.nonneg h.site).continuousOn isOpen_Ioi) hr

theorem stripGap_continuousAt (h : StripEntropy S b) (hr : 0 < r) :
    ContinuousAt (stripGap S) r :=
  continuousAt_const.sub (h.stripRate_continuousAt hr)

theorem contactRate_continuousAt (h : StripEntropy S b) (hr : 0 < r) :
    ContinuousAt (contactRate S) r := by
  have hp := mul_pos two_pos hr
  have hs := (h.stripRate_continuousAt hp).comp
    (show ContinuousAt (fun t : ℝ => 2*t) r from continuousAt_const.mul continuousAt_id)
  exact ((continuousAt_const.mul continuousAt_id).mul (rootMean_continuousAt h.site hr)).sub hs

theorem diskRemainder_deriv (h : StripEntropy S b) (hr : 0 < r) :
    HasDerivAt (diskRemainder S) (π * (contactRate S r - stripGap S (2*r))) r := by
  have hd := (h.straightSweep hr).disk.sub ((hasDerivAt_id' r).const_mul (π * stripCeiling S))
  convert! hd using 1
  unfold contactRate stripGap
  ring

theorem diskRemainder_ac (h : StripEntropy S b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    AbsolutelyContinuousOnInterval (diskRemainder S) x y :=
  (diskCost_ac h.site hx hxy).fun_sub (contDiffOn_id.absolutelyContinuousOnInterval.const_mul _)

theorem intervalIntegrable_contactRate (h : StripEntropy S b) (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (contactRate S) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  exact fun _ hr => (h.contactRate_continuousAt (hx.trans_le hr.1)).continuousWithinAt

theorem intervalIntegrable_stripGap (h : StripEntropy S b) (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun r => stripGap S (2*r)) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  intro t ht
  have hp := mul_pos two_pos (hx.trans_le ht.1)
  exact ((h.stripGap_continuousAt hp).comp
    (show ContinuousAt (fun r : ℝ => 2*r) t from continuousAt_const.mul continuousAt_id)).continuousWithinAt

theorem diskRemainder_sub (h : StripEntropy S b) (hx : 0 < x) (hxy : x ≤ y) :
    diskRemainder S y - diskRemainder S x =
      π * ((∫ r in x..y, contactRate S r) - ∫ r in x..y, stripGap S (2*r)) := by
  rw [← (h.diskRemainder_ac hx.le hxy).integral_deriv_eq_sub,
    ← intervalIntegral.integral_sub (h.intervalIntegrable_contactRate hx hxy)
      (h.intervalIntegrable_stripGap hx hxy), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hxy]
  exact fun _ hr => (h.diskRemainder_deriv (hx.trans_le hr.1)).deriv

end StripEntropy

namespace DiskExterior

theorem diskRemainder_le (hd : DiskExterior S C d) (h : StripEntropy S b)
    (he : ExteriorMonotone S) (hr : max 1 (4*d) ≤ r) :
    diskRemainder S r ≤ 141*C/4 := by
  have ht := (hd.limit h.submod h.translate h.site he h.empty h.nonneg).2 r hr
  rw [hd.diskSlope_eq h.submod h.translate h.empty h.nonneg h.site he] at ht
  unfold diskRemainder
  linarith only [ht]

theorem disk_derivative_lower (hd : DiskExterior S C d) (h : StripEntropy S b)
    (he : ExteriorMonotone S) (hr : max 1 (4*d) ≤ r) :
    -141*C/4 ≤ r * deriv (diskCost S) r - diskCost S r := by
  have hp := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hg := (hd.ratio_monotone h.submod h.translate h.site he h.empty h.nonneg).derivWithin_nonneg
    (x := r)
  have ht := diskRatio_hasDerivAt C hp (h.straightSweep hp).disk.differentiableAt
  rw [ht.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ r hr), le_div_iff₀ (sq_pos_of_pos hp)] at hg
  linarith only [hg]

theorem tendsto_disk_perimeter (hd : DiskExterior S C d) (h : StripEntropy S b)
    (he : ExteriorMonotone S) :
    Tendsto (fun r => diskCost S r / r) atTop (𝓝 (π * stripCeiling S)) := by
  rw [← hd.diskSlope_eq h.submod h.translate h.empty h.nonneg h.site he]
  exact (hd.limit h.submod h.translate h.site he h.empty h.nonneg).1

theorem integral_gap_le (hd : DiskExterior S C d) (h : StripEntropy S b)
    (he : ExteriorMonotone S) (hx : 0 < x) (hdx : d ≤ x) (hxy : x ≤ y) :
    π * (∫ r in x..y, stripGap S (2*r)) ≤ C/2 * Real.log (y/x) := by
  have hi : IntervalIntegrable (fun r : ℝ => r⁻¹) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact continuousOn_id.inv₀ (fun _ hr => (hx.trans_le hr.1).ne')
  have hz : 0 ∉ uIcc x y := by
    rw [uIcc_of_le hxy]
    exact fun hz => hx.not_ge hz.1
  rw [← integral_inv hz, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hxy ((h.intervalIntegrable_stripGap hx hxy).const_mul _)
    (hi.const_mul _)
  intro t ht
  have hu := hd.stripGap_le h.submod h.translate h.empty h.nonneg h.site he
    (mul_pos two_pos (hx.trans_le ht.1)) (mul_le_mul_of_nonneg_left (hdx.trans ht.1) two_pos.le)
  apply hu.trans
  exact le_of_eq (by ring)

/-- Both the integrated loss and the disk remainder have an explicit
one-sided logarithmic budget, starting from any sufficiently large x. -/
theorem integral_contact_le (hd : DiskExterior S C d) (h : StripEntropy S b)
    (he : ExteriorMonotone S) (hx : max 1 (4*d) ≤ x) (hxy : x ≤ y) :
    π * (∫ r in x..y, contactRate S r) ≤
      141*C/4 - diskRemainder S x + C/2 * Real.log (y/x) ∧
    diskRemainder S x - C/2 * Real.log (y/x) ≤ diskRemainder S y := by
  have hx' := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hdx : d ≤ x := by linarith [(le_max_right _ _).trans hx]
  have hu := hd.diskRemainder_le h he (hx.trans hxy)
  have hv := h.diskRemainder_sub hx' hxy
  have hw := hd.integral_gap_le h he hx' hdx hxy
  have hn : 0 ≤ ∫ r in x..y, contactRate S r :=
    intervalIntegral.integral_nonneg hxy (fun _ hr => (h.straightSweep (hx'.trans_le hr.1)).nonneg)
  constructor <;> linarith only [hu,hv,hw,mul_nonneg Real.pi_pos.le hn]

end DiskExterior
end UniqueCFT.Entropy.Sweep
end
