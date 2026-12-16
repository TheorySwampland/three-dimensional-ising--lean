module

public import UniqueCFT.Lattice.Inner.Polygon.Short
public import UniqueCFT.Lattice.Inner.Polygon.Upper
public import UniqueCFT.Lattice.Inner.Polygon.RectangleEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single lower-error function for all polygon orders up to n,
after the endpoint singularity is taken out. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open UniqueCFT.Geometry.Polygon
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Loop QFTModel.Ising3D
open UniqueCFT.Entropy.Sweep.Inner.Polygon

namespace PolygonLabel

def radialDeficit (ν : CriticalState) (p γ K : ℝ) (n : ℕ) (s : ℝ) :=
  K * (n:ℝ)^γ * (rawPolygonMoment ν γ s + cutSlope ν (baseMask p) s)

variable {ν : CriticalState} {α p γ K q s : ℝ} {m n : ℕ}

theorem radialDeficit_measurable (ν : CriticalState) (p γ K : ℝ) (n : ℕ) :
    Measurable (radialDeficit ν p γ K n) :=
  ((measurable_rawPolygonMoment ν γ).add
    ((horizontal_angle (powerTest p)).slope_measurable ν)).const_mul _

theorem radialDeficit_nonneg (ν : CriticalState) (p : ℝ) (hγ : 0 < γ) (hK : 0 ≤ K)
    (n : ℕ) (s : ℝ) : 0 ≤ radialDeficit ν p γ K n s :=
  mul_nonneg (mul_nonneg hK (rpow_nonneg (Nat.cast_nonneg n) _))
    (add_nonneg (rawPolygonMoment_nonneg ν hγ s)
      ((horizontal_angle (powerTest p)).slope_bounds ν s).1)

theorem radialDeficit_bound (ν : CriticalState) (hα : 0 < α) (p : ℝ)
    (hγ : 0 < γ) (hK : 0 ≤ K) (n : ℕ) (t : ℝ) :
    Weighted α (radialDeficit ν p γ K n) t ∧
    smooth α (radialDeficit ν p γ K n) t ≤
      K * (n:ℝ)^γ * (1 + polygonMoment ν α γ t + baseReading ν α p t) := by
  have hi := rawPolygonMoment_weighted ν hα hγ t
  have hj : Weighted α (cutSlope ν (baseMask p)) t :=
    (horizontal_angle (powerTest p)).slope_weighted ν hα t
  refine ⟨(hi.add hj).scale _,?_⟩
  unfold radialDeficit
  rw [smooth_scale, smooth_add hi hj, rawPolygonMoment_smooth ν hα hγ]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (le_add_of_nonneg_left zero_le_one) _)
    (mul_nonneg hK (rpow_nonneg (Nat.cast_nonneg n) _))

theorem order_power (hγ : 0 ≤ γ) (hp : p ≤ γ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (m:ℝ)^p ≤ (n:ℝ)^γ :=
  (rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) hp).trans
    (rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) hγ)

theorem radialDeficit_dominates (ν : CriticalState) (hγ : 0 < γ) (hp : p ≤ γ)
    (hK : 0 ≤ K) (hm : 2 ≤ m) (hmn : m ≤ n) (hq : 0 < q) (hs : s < log q) :
    K * residual ν (fun _ => 1) (side m q (exp s) / exp s) s +
      K * (m:ℝ)^p * cutSlope ν (baseMask p) s ≤
    endpointKernel γ (log q - s) * radialDeficit ν p γ K n s := by
  have hk := endpointKernel_ge γ (sub_nonneg.mpr hs.le)
  have h₁ := mul_le_mul_of_nonneg_left
    ((residual_short ν hγ hm hq hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (order_power hγ.le le_rfl hm hmn) (zero_le_one.trans hk))
        (rawPolygonMoment_nonneg ν hγ s))) hK
  have h₂ : (m:ℝ)^p ≤ endpointKernel γ (log q - s) * (n:ℝ)^γ :=
    (order_power hγ.le hp hm hmn).trans
      (le_mul_of_one_le_left (rpow_nonneg (Nat.cast_nonneg n) _) hk)
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hK)
    ((horizontal_angle (powerTest p)).slope_bounds ν s).1)).trans_eq ?_
  unfold radialDeficit baseMask
  ring

theorem lower_common (hl : RadialLower ν p K) (hγ : 0 < γ) (hp : p ≤ γ)
    (hK : 0 ≤ K) (hm : 2 ≤ m) (hmn : m ≤ n) (hq : 0 < q) :
    ∀ᵐ s ∂volume.restrict (Iio (log q)),
      π * straightLog (planeEntropy ν) s -
        endpointKernel γ (log q - s) * radialDeficit ν p γ K n s ≤
      deriv (fun x => polygonCost (planeEntropy ν) m q (exp x)) s := by
  filter_upwards [ae_restrict_mem measurableSet_Iio,hl m hm q hq] with s hs he
  rw [sub_sub] at he
  exact (sub_le_sub_left (radialDeficit_dominates ν hγ hp hK hm hmn hq hs) _).trans he

theorem common_difference {f g a k d F G : ℝ} (hk : 1 ≤ k) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : a - k*d ≤ f) (hg : a - k*d ≤ g) (hu : f ≤ a + F) (hv : g ≤ a + G) :
    |f-g| ≤ k * (F + G + d) := by
  have he := le_mul_of_one_le_left (add_nonneg hF hG) hk
  rw [mul_add k (F+G)]
  exact abs_le.mpr ⟨by linarith only [he,hF,hf,hv], by linarith only [he,hG,hg,hu]⟩

end PolygonLabel
end UniqueCFT.Selection.FiniteArm
end
