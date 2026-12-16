module

public import UniqueCFT.Lattice.Inner.Polygon.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a fixed time the derivative measured by the edge of the regular
polygon is controlled by the two endpoint values of its corrected
entropy and the uniform strip bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open scoped Interval ENNReal

namespace PolygonLabel
variable {ν : CriticalState} {n : ℕ} {D v r x : ℝ}

/-- The endpoint difference for a fixed disk radius. -/
def endpointChange (ν : CriticalState) (n : ℕ) (v r : ℝ) :=
  polygonCost (planeEntropy ν) n (radius n v hi r) r -
    polygonCost (planeEntropy ν) n (radius n v lo r) r

theorem change_eq (ν : CriticalState) (n : ℕ) (v r : ℝ) :
    endpointChange ν n v r = labelCost (planeEntropy ν) n v r hi - labelCost (planeEntropy ν) n v r lo -
      (hi-lo) * (n * sideSpeed n v r * stripCeiling (planeEntropy ν)) := by
  have h := congrArg (fun a : ℝ => n * a * stripCeiling (planeEntropy ν))
    (side_affine n v r lo hi)
  unfold endpointChange polygonCost labelCost
  linarith only [h]

theorem scaled_gap (hD : ∀ t, pairLog (planeEntropy ν) t ≤ D)
    (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hr : 0 < r) (hx : x ∈ Icc lo hi) :
    (n:ℝ) * v * r * stripGap (planeEntropy ν) (2 * radius n v x r) ≤ 16*D := by
  have hq := hr.trans_le (label_radius hn hv hl hr hx)
  have hg := hD (log (radius n v x r))
  rw [pairLog, exp_log hq] at hg
  have hg' := planeStripGap_nonneg ν (mul_pos two_pos hq)
  have hu := mul_le_mul_of_nonneg_right (show (1/16:ℝ) ≤ x from hx.1)
    (mul_nonneg (show 0 ≤ (n:ℝ) * v * r by positivity) hg')
  have he : x * ((n:ℝ)*v*r * stripGap (planeEntropy ν) (2 * radius n v x r)) ≤ D := by
    refine le_trans (le_of_eq ?_) hg
    unfold radius
    ring
  linarith only [hu,he]

theorem charge_le (hD : ∀ t, pairLog (planeEntropy ν) t ≤ D)
    (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hr : 0 < r) (hx : x ∈ Icc lo hi)
    (hd : DifferentiableAt ℝ (labelCost (planeEntropy ν) n v r) x) :
    (n:ℝ) * v * sideFactor n * charge ν n v r x ≤
      deriv (labelCost (planeEntropy ν) n v r) x -
        n * sideSpeed n v r * stripCeiling (planeEntropy ν) + sideFactor n * (16*D) := by
  have he := label_derivative_lower (planeStripEntropy ν) hn hv hl hr hx hd
  have hf : 0 ≤ sideFactor n := (by norm_num : (0:ℝ) ≤ 3).trans
    (sideFactor_bounds (by omega : 2 ≤ n)).1
  have hu := mul_le_mul_of_nonneg_left (scaled_gap hD hn hv hl hr hx) hf
  dsimp only [sideSpeed] at he
  unfold charge sideDerivative sideSpeed
  linarith only [he,hu]

theorem charge_average (hD : ∀ t, pairLog (planeEntropy ν) t ≤ D)
    (hn : 256 ≤ n) (hv : 0 < v) (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ))
    (hr : 0 < r) :
    Integrable (charge ν n v r) uniform.law.toMeasure ∧
    (n:ℝ) * v * (∫ x, charge ν n v r x ∂uniform.law.toMeasure) ≤
      16 * max (endpointChange ν n v r) 0 + 16 * D := by
  let F := labelCost (planeEntropy ν) n v r
  let P := (n:ℝ) * v * sideFactor n
  let B := (n:ℝ) * sideSpeed n v r * stripCeiling (planeEntropy ν)
  have hF : AbsolutelyContinuousOnInterval F lo hi :=
    labelCost_ac (planeStripEntropy ν) hn hv hl hr
  have hm : AEMeasurable (charge ν n v r) uniform.law.toMeasure :=
    charge_measurable ν hn hv hl (R := fun _ => r) (Y := id)
      continuous_const continuous_id (uniform.support.mono fun _ hx => ⟨hr,hx⟩)
  have hd : ∀ᵐ x ∂uniform.law.toMeasure, DifferentiableAt ℝ F x := by
    change ∀ᵐ x ∂uniformLabel lo hi, DifferentiableAt ℝ F x
    rw [uniformLabel.ae_iff, ae_restrict_iff' measurableSet_Icc]
    simpa only [uIcc_of_le ordered.le] using hF.ae_differentiableAt
  have hint : Integrable (deriv F) uniform.law.toMeasure := by
    have hk := (intervalIntegrable_iff_integrableOn_Icc_of_le ordered.le).mp
      hF.intervalIntegrable_deriv
    exact hk.smul_measure (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr ordered)).ne')
  have hp := (sideFactor_bounds (by omega : 2 ≤ n)).1
  have hf := (by norm_num : (0:ℝ) < 3).trans_le hp
  have hP : 0 < P := mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hv) hf
  have hh : ∀ᵐ x ∂uniform.law.toMeasure, P * charge ν n v r x ≤
      deriv F x - B + sideFactor n * (16*D) := by
    filter_upwards [hd, uniform.support] with x hx hu
    exact charge_le hD hn hv hl hr hu hx
  have hu := (hint.sub (integrable_const B)).add (integrable_const (sideFactor n * (16*D)))
  have hj : Integrable (charge ν n v r) uniform.law.toMeasure := by
    refine (hu.div_const P).mono_nonneg hm.aestronglyMeasurable ?_ ?_
    · exact uniform.support.mono fun _ hx => charge_nonneg ν hn hv hl hr hx
    · exact hh.mono fun _ hx => (le_div_iff₀' hP).mpr hx
  refine ⟨hj, ?_⟩
  have hle := integral_mono_ae (hj.const_mul P) hu hh
  rw [integral_const_mul,integral_add' (hint.sub (integrable_const _)) (integrable_const _),
    integral_sub' hint (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at hle
  have he : (hi - lo) * (∫ x, deriv F x ∂uniform.law.toMeasure) = F hi - F lo :=
    (uniformLabel.integral ordered _).trans hF.integral_deriv_eq_sub
  have hc : endpointChange ν n v r = F hi - F lo - (hi-lo) * B := change_eq _ _ _ _
  rw [width] at he hc
  unfold P at hle
  apply le_of_mul_le_mul_left _ hf
  linarith only [hle,he,hc,le_max_left (endpointChange ν n v r) 0,
    mul_le_mul_of_nonneg_right hp (le_max_right (endpointChange ν n v r) 0)]

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
