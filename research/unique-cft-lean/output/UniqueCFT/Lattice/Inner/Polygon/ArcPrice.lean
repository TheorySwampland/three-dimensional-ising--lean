module

public import UniqueCFT.Lattice.Inner.Polygon.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integration of the small and large angle bounds against the
physical root pressure. After perimeter subtraction the radial
derivative has the same leading coefficient at every polygon order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon Shoulder WingMotion

namespace PolygonLabel

variable {ν : CriticalState} {n : ℕ} {α p a b q s θ φ : ℝ}


def arcFactor (b : ℝ) := 16 * (1 + π/2 * (bandWeight b)⁻¹)

/-- A fixed angular correction and a uniform strip correction. -/
def arcPrice (ν : CriticalState) (p b a X s : ℝ) :=
  arcFactor b * (solo ν a s + (b/4)⁻¹ * cutSlope ν (baseMask p) s) + 8 * X

theorem arcFactor_nonneg (hb : 0 < b) : 0 ≤ arcFactor b := by
  have hx := bandWeight_pos hb
  unfold arcFactor
  positivity

theorem arcPrice_measurable (ν : CriticalState) (p b a X : ℝ) :
    Measurable (arcPrice ν p b a X) :=
  (((solo_measurable ν a).add
    (((horizontal_angle (powerTest p)).slope_measurable ν).const_mul _)).const_mul _).add_const _

theorem arcPrice_nonneg (ν : CriticalState) {X : ℝ} (p : ℝ) (hb : 0 < b)
    (ha : a ∈ Ioo 0 π) (hX : 0 ≤ X) (s : ℝ) : 0 ≤ arcPrice ν p b a X s :=
  add_nonneg (mul_nonneg (arcFactor_nonneg hb) (add_nonneg (solo_nonneg ν ha s)
    (mul_nonneg (by positivity) ((horizontal_angle (powerTest p)).slope_bounds ν s).1)))
    (by positivity)

theorem arc_integral_upper (ν : CriticalState) (hn : 2 ≤ n) (ht : exp s < q)
    (hp : p ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) :
    2 * n * (exp s)^2 * (∫ θ in Ioo 0 (turn n), radialWeight n θ * radialDrop ν n q s θ) ≤
      sideFactor n * straightLog (planeEntropy ν) s +
      16 * (solo ν (shoulderSize n b) s + π/2 * bandError ν p b (shoulderSize n b) s) := by
  have ha := shoulderSize_mem hn hb.1
  have hi := integrable_radialDrop ν n q s (turn n)
  have hj : IntegrableOn (fullProfile (planeEntropy ν) (exp s)) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_fullProfile (planeStripEntropy ν).site unitMask (exp s)
  obtain ⟨hk,hv⟩ := tipError_integral ν ha s
  have hl := integrable_const (μ := volume.restrict (Ioo 0 (π/2)))
    (bandError ν p b (shoulderSize n b) s)
  rw [← integral_foldedArc hn _ hi (radialDrop_reflect ν n q s)]
  have hg : IntegrableOn (fun θ => tipError ν (shoulderSize n b) s θ +
      bandError ν p b (shoulderSize n b) s) (Ioo 0 (π/2)) := Integrable.add hk hl
  have he := integral_mono_ae (integrable_foldedArc hn (exp s) hi)
    ((hj.const_mul (sideFactor n)).add (hg.const_mul 16))
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hθ => folded_upper ν hn ht hp hb hθ)
  simp only [Pi.add_apply] at he
  rw [integral_add (hj.const_mul _) (hg.const_mul _),
    integral_const_mul,integral_const_mul,integral_add hk hl,
    hv,fullProfile_straight,setIntegral_const,volume_real_Ioo,sub_zero,
    max_eq_left pi_div_two_pos.le,smul_eq_mul] at he
  exact he

theorem arc_derivative_upper (ν : CriticalState) {X : ℝ} (hn : 2 ≤ n) (ht : exp s < q)
    (hp : p ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hX : pairLog (planeEntropy ν) s ∈ Icc 0 X) :
    2 * n * (exp s)^2 * (∫ θ in Ioo 0 (turn n), radialWeight n θ * radialDrop ν n q s θ) -
      (sideFactor n - π) * (straightLog (planeEntropy ν) s - pairLog (planeEntropy ν) s) ≤
      π * straightLog (planeEntropy ν) s + arcPrice ν p b (shoulderSize n b) X s := by
  have hh := mul_le_mul ((sub_le_self (sideFactor n) pi_pos.le).trans
    (sideFactor_bounds hn).2) hX.2 hX.1 (by norm_num : (0:ℝ) ≤ 8)
  have hx : 0 ≤ (b/4)⁻¹ * cutSlope ν (baseMask p) s :=
    mul_nonneg (inv_nonneg.mpr (div_nonneg hb.1.le (by norm_num)))
      ((horizontal_angle (powerTest p)).slope_bounds ν s).1
  have he := arc_integral_upper ν hn ht hp hb
  unfold arcPrice arcFactor
  unfold bandError at he
  linarith only [hh,hx,he]

end PolygonLabel
end UniqueCFT.Selection.FiniteArm
end
