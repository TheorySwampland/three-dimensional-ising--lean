module

public import UniqueCFT.Geometry.Pulse.ArmQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds near the two endpoints of a semicircle. The width itself is
not Lipschitz there. Multiplying a change of width by the sum of the
two widths recovers a Lipschitz quantity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Arm

variable {R K L x y u v k D Y : ℝ}

/-- Relative horizontal displacement in the frame of the initial cap. -/
def horizontal (x y k v D : ℝ) : ℝ := y-x + (1 + k*v)*D

def widthFactor (R K : ℝ) : ℝ := 2 * R / (1 - K * R)

def travelFactor (R K L : ℝ) : ℝ := (L + widthFactor R K) / (1 - K * R)

theorem velocity_le (hK : 0 < K) (hv : |v| ≤ R) (hκ : |k| ≤ K) :
    |k*v| ≤ K*R := by
  rw [abs_mul]
  exact mul_le_mul hκ hv (abs_nonneg _) hK.le

theorem travel_le (hK : 0 < K) (hk : K*R < 1) (hv : |v| ≤ R) (hκ : |k| ≤ K)
    (hY : Y = horizontal x y k v D) :
    (1 - K*R)*|D| ≤ |Y| + |y-x| := by
  have h₁ : 1-K*R ≤ 1+k*v := by linarith [(abs_le.mp (velocity_le hK hv hκ)).1]
  have he : Y - (y-x) = (1+k*v)*D := by rw [hY, horizontal, add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_right h₁ (abs_nonneg D)).trans ?_
  rw [← abs_of_pos ((sub_pos.mpr hk).trans_le h₁), ← abs_mul, ← he]
  exact abs_sub _ _

theorem travel_width (hR : 0 < R) (hK : 0 < K) (hk : K*R < 1)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2)
    (hκ : |k| ≤ K) (hY : Y = horizontal x y k v D) :
    |D| * (x+y) ≤ widthFactor R K * (|Y| + |v-u|) := by
  have hr : x + y ≤ 2*R := by
    have hx' : x ≤ R := by nlinarith [sq_nonneg u]
    have hy' : y ≤ R := by nlinarith [sq_nonneg v]
    linarith
  have he := mul_le_mul_of_nonneg_right (travel_le hK hk hv hκ hY) (add_nonneg hx hy)
  have h₁ := mul_le_mul_of_nonneg_left hr (abs_nonneg Y)
  have h₂ := arm_width_product hu hv hx hy hxu hyv
  rw [widthFactor, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hk)]
  linarith only [he, h₁, h₂]

theorem travel_sq (hR : 0 < R) (hK : 0 < K) (hk : K*R < 1)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2)
    (hκ : |k| ≤ K) (hY : Y = horizontal x y k v D) (hd : |D| ≤ L) :
    D^2 ≤ travelFactor R K L * (|Y| + |v-u|) := by
  have h₁ := mul_le_mul_of_nonneg_right (travel_le hK hk hv hκ hY) (abs_nonneg D)
  have h₂ := mul_le_mul_of_nonneg_left hd (abs_nonneg Y)
  have h₃ := mul_le_mul_of_nonneg_left
    (show |y-x| ≤ x+y from abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg D)
  have h₄ := travel_width hR hK hk hu hv hx hy hxu hyv hκ hY
  have h₅ := mul_nonneg ((abs_nonneg _).trans hd) (abs_nonneg (v-u))
  rw [travelFactor, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hk), ← sq_abs]
  linarith only [h₁, h₂, h₃, h₄, h₅]

end UniqueCFT.Geometry.Pulse.Arm
end
