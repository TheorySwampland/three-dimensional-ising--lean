module

public import UniqueCFT.Geometry.Pulse.ArmWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform control of elapsed time by the changes in the horizontal
and outgoing null coordinates. The estimate is uniform through the
top and bottom tips of the moving disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Arm

variable {R K L x y u v k e b D Y : ℝ}

def relativeFactor (R K L : ℝ) : ℝ :=
  2 * (K*L) + (K*L)^2 + 2*K*widthFactor R K + 3*K*travelFactor R K L

def timeFactor (R K L : ℝ) : ℝ := relativeFactor R K L * (1 + K*L)

/-- Twice the time difference in the original frame. -/
def elapsed (b Y u v k e D y : ℝ) : ℝ :=
  2*b*Y + b^2*(v-u) + 2*k*D*y + (k^2*v+k+e)*D^2

theorem relativeFactor_nonneg (hR : 0 < R) (hL : 0 < L) (hK : 0 < K) (hk : K*R < 1) :
    0 ≤ relativeFactor R K L := by
  have h := sub_pos.mpr hk
  unfold relativeFactor travelFactor widthFactor
  positivity

theorem timeFactor_nonneg (hR : 0 < R) (hL : 0 < L) (hK : 0 < K) (hk : K*R < 1) :
    0 ≤ timeFactor R K L :=
  mul_nonneg (relativeFactor_nonneg hR hL hK hk) (by positivity)

private theorem coefficient_le (hK : 0 < K) (hk : K*R < 1)
    (hv : |v| ≤ R) (hκ : |k| ≤ K) (he : k^2 + 2*K*|e| ≤ K^2) :
    |k^2*v+k+e| ≤ 3*K := by
  have ha : |k^2*v| ≤ K := by
    rw [sq, mul_assoc, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((velocity_le hK hv hκ).trans hk.le)).trans hκ
  have hb : |e| ≤ K := by
    apply (mul_le_mul_iff_right₀ hK).mp
    nlinarith only [he, sq_nonneg k, sq_nonneg K]
  linarith only [abs_add_le (k^2*v+k) e, abs_add_le (k^2*v) k, ha, hκ, hb]

theorem elapsed_relative (hR : 0 < R) (hK : 0 < K) (hk : K*R < 1)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2)
    (hκ : |k| ≤ K) (he : k^2 + 2*K*|e| ≤ K^2)
    (hb : |b| ≤ K*L) (hY : Y = horizontal x y k v D) (hd : |D| ≤ L) :
    |elapsed b Y u v k e D y| ≤ relativeFactor R K L * (|Y| + |v-u|) := by
  let M := |Y| + |v-u|
  have h₁ : |2*b*Y| ≤ 2*(K*L)*M := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le_two)
      (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) (mul_nonneg zero_le_two
        ((abs_nonneg _).trans hb))
  have h₂ : |b^2*(v-u)| ≤ (K*L)^2*M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg b), ← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 2)
      (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) (sq_nonneg _)
  have h₃ : |2*k*D*y| ≤ 2*K*widthFactor R K*M := by
    have hdy : |D| * y ≤ widthFactor R K*M :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (abs_nonneg D)).trans
        (travel_width hR hK hk hu hv hx hy hxu hyv hκ hY)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_assoc (2*|k|), mul_assoc (2*K)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hκ zero_le_two) hdy
      (mul_nonneg (abs_nonneg _) hy) (by positivity)
  have h₄ : |(k^2*v+k+e)*D^2| ≤ 3*K*travelFactor R K L*M := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg D), mul_assoc (3*K)]
    exact mul_le_mul (coefficient_le hK hk hv hκ he)
      (travel_sq hR hK hk hu hv hx hy hxu hyv hκ hY hd) (sq_nonneg _) (by positivity)
  unfold elapsed relativeFactor
  dsimp only [M] at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄, abs_add_le (2*b*Y) (b^2*(v-u)),
    abs_add_le (2*b*Y + b^2*(v-u)) (2*k*D*y),
    abs_add_le (2*b*Y + b^2*(v-u) + 2*k*D*y) ((k^2*v+k+e)*D^2)]

theorem elapsed_le (hR : 0 < R) (hL : 0 < L) (hK : 0 < K) (hk : K*R < 1)
    (hu : |u| ≤ R) (hv : |v| ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxu : x^2+u^2=R^2) (hyv : y^2+v^2=R^2)
    (hκ : |k| ≤ K) (he : k^2 + 2*K*|e| ≤ K^2)
    (hb : |b| ≤ K*L) (hY : Y = horizontal x y k v D) (hd : |D| ≤ L) :
    |elapsed b Y u v k e D y| ≤ timeFactor R K L * (|Y + b*(v-u)| + |v-u|) := by
  refine (elapsed_relative hR hK hk hu hv hx hy hxu hyv hκ he hb hY hd).trans ?_
  rw [timeFactor, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (relativeFactor_nonneg hR hL hK hk)
  have ht := abs_sub (Y + b*(v-u)) (b*(v-u))
  rw [add_sub_cancel_right, abs_mul] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right hb (abs_nonneg (v-u)),
    mul_nonneg ((abs_nonneg _).trans hb) (abs_nonneg (Y + b*(v-u)))]

end UniqueCFT.Geometry.Pulse.Arm
end
