module

public import StressTensor.IsingIII.OPE.Buffered.Ordered
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identification of the normalized pair with the ordered two-point
operator for any non-horizontal direction. The cut may approach
either magnetic point strictly from within the time interval. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale (space)
open Joint
open UniqueCFT UniqueCFT.GNS.Spectrum RealTime
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero foot)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

variable (M : RealTime.Unit.Model μ R p) {r s t : ℝ}

def minusSite (y : Place) (e : Point 2) (r : ℝ) : Point 2 := join 0 y - (r/2) • e

def plusSite (y : Place) (e : Point 2) (r : ℝ) : Point 2 := join 0 y + (r/2) • e

theorem minus_time (y : Place) (e : Point 2) (r : ℝ) :
    minusSite y e r 0 = -(r/2 * e 0) := by
  rw [minusSite, Pi.sub_apply, join_zero, zero_sub, Pi.smul_apply, smul_eq_mul]

theorem plus_time (y : Place) (e : Point 2) (r : ℝ) :
    plusSite y e r 0 = r/2 * e 0 := by
  rw [plusSite, Pi.add_apply, join_zero, zero_add, Pi.smul_apply, smul_eq_mul]

private theorem time_le {e : Point 2} (he : radius e = 1) (hr : 0 < r) :
    r/2 * e 0 ≤ r/2 := by
  have hn := (norm_le_pi_norm e 0).trans (UniqueCFT.norm_le_euclidean_radius e)
  rw [Real.norm_eq_abs, he] at hn
  exact mul_le_of_le_one_right (half_pos hr).le ((le_abs_self _).trans hn)

theorem left_gap (y : Place) {e : Point 2} (he : radius e = 1) (hr : 0 < r) (hs : r ≤ s) :
    -s < minusSite y e r 0 := by
  rw [minus_time]
  linarith only [time_le he hr, hr, hs]

theorem right_gap (y : Place) {e : Point 2} (he : radius e = 1) (hr : 0 < r) (ht : r ≤ t) :
    plusSite y e r 0 < t := by
  rw [plus_time]
  linarith only [time_le he hr, hr, ht]

/-- Exact equality as bounded operators. The middle cut can be chosen
anywhere strictly between the two times, with no uniform inner gap. -/
theorem dampedPair_ordered (y : Place) (e : Point 2) (he : radius e = 1)
    (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) {m : ℝ}
    (h₁ : minusSite y e r 0 < m) (h₂ : m < plusSite y e r 0) :
    dampedPair D M y e s t r = r ^ (2 * Δ) •
      orderedPair h ha M (minusSite y e r) (plusSite y e r)
        (left_gap y he hr hs) h₁ h₂ (right_gap y he hr ht) := by
  have hp : 0 < r/32 := by positivity
  have hL : r/32 ≤ minusSite y e r 0 - -s := by
    rw [minus_time]
    linarith only [time_le he hr,hr,hs]
  have hU : r/32 ≤ t - plusSite y e r 0 := by
    rw [plus_time]
    linarith only [time_le he hr,hr,ht]
  have hsep : r/32 + r/32 < dist (minusSite y e r) (plusSite y e r) := by
    rw [dist_comm]
    exact lt_of_lt_of_le (by linarith : r/32 + r/32 < r/2)
      (Joint.pair_distance (join 0 y) he (half_pos hr))
  refine ContinuousLinearMap.ext fun η => ext_inner_left ℂ fun ξ => ?_
  rw [dampedPair_integral D M _ _ _ _ hr, smul_apply, ← Complex.coe_smul,
    inner_smul_right, orderedPair_inner h ha M _ _ _ _ _ _ hp hL hU hsep, L2.inner_def,
    ← integral_const_mul]
  apply integral_congr_ae
  let Y := M.receiveIso (tangent h p ha) t η
  have hq := Chain.magnetic_cap h p (minusSite y e r) hp
  have hv := Chain.magnetic_cap h p (plusSite y e r) hp
  filter_upwards [magneticPair_ae D.coherent Δ (join 0 y) e hr,
    multiplier_ae hq (multiplier hv Y), multiplier_ae hv Y] with ω hω hq' hv'
  rw [hω, RCLike.inner_apply, hq', hv', Complex.ofReal_mul, Complex.ofReal_mul]
  change _ * (_ * ((Probe.representative h p (plusSite y e r) (r/32) ω : ℂ) *
    (Probe.representative h p (minusSite y e r) (r/32) ω : ℂ))) * Y ω = _
  ring

theorem minus_before (y : Place) {e : Point 2} (hr : 0 < r) (he : 0 < e 0) :
    minusSite y e r 0 < 0 := by
  rw [minus_time]
  exact neg_neg_of_pos (mul_pos (half_pos hr) he)

theorem plus_after (y : Place) {e : Point 2} (hr : 0 < r) (he : 0 < e 0) :
    0 < plusSite y e r 0 := by
  rw [plus_time]
  exact mul_pos (half_pos hr) he

/-- Reversing the spatial direction swaps the two points. It suffices
to order the pair using its uniquely future-pointing orientation. -/
theorem ordered_orientation (y : Place) (e : Point 2) (he : radius e = 1)
    (h₀ : e 0 ≠ 0) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    ∃ v : Point 2, (v = e ∨ v = -e) ∧ ∃ (hv : radius v = 1) (hp : 0 < v 0),
      dampedPair D M y e s t r = r ^ (2 * Δ) •
        orderedPair h ha M (minusSite y v r) (plusSite y v r)
          (left_gap y hv hr hs) (minus_before y hr hp) (plus_after y hr hp)
          (right_gap y hv hr ht) := by
  rcases h₀.lt_or_gt with hn | hp
  · have hm : radius (-e) = 1 := by simpa [radius] using he
    have hv : 0 < (-e) 0 := neg_pos.mpr hn
    exact ⟨-e, Or.inr rfl, hm, hv, (dampedPair_neg D M y e s t hr).symm.trans
      (dampedPair_ordered D M y (-e) hm hr hs ht (minus_before y hr hv) (plus_after y hr hv))⟩
  exact ⟨e, Or.inl rfl, he, hp,
    dampedPair_ordered D M y e he hr hs ht (minus_before y hr hp) (plus_after y hr hp)⟩

end StressTensor.IsingIII.OPE.Buffered
end
