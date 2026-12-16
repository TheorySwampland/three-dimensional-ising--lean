module

public import UniqueCFT.Geometry.Pulse.ArmElapsed
public import UniqueCFT.Geometry.Pulse.ArmSlope
public import UniqueCFT.Geometry.Pulse.ArmMinkowski
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A uniform spacelike bound for every pair of points on a swept arm.
The calculation is made in the frame of the first semicircle; its
Minkowski square is independent of that frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Arm

open Set Wedge

variable {R K L r s u v k e : ℝ} {b c : ℝ → ℝ}

theorem width_circle (hu : |u| ≤ R) : width R u ^ 2 + u ^ 2 = R ^ 2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hi
  rw [width, Real.sq_sqrt (sub_nonneg.mpr hi), sub_add_cancel]

private theorem frame_square (right : Bool)
    (hb : b s = b r + k * (s-r))
    (hc : c s = c r + (b r + b s) * (s-r) + e * (s-r)^2) :
    Slice.square (cap R right s (b s) (c s) v) (cap R right r (b r) (c r) u) =
      (v-u)^2 + (width R v - width R u)^2 +
        2 * (width R v * (1+k*u) - width R u * (1+k*v)) * (s-r) +
        ((1+k*u)*(1+k*v)-e*(v-u)) * (s-r)^2 := by
  rw [hc, hb]
  cases right <;> simp only [Slice.square, cap, orient_false, orient_true] <;> ring

private theorem frame_time (right : Bool)
    (hb : b s = b r + k * (s-r))
    (hc : c s = c r + (b r + b s) * (s-r) + e * (s-r)^2) :
    2 * (time (cap R right s (b s) (c s) v) - time (cap R right r (b r) (c r) u)) =
      elapsed (b r) (horizontal (width R u) (width R v) k v (s-r)) u v k e (s-r) (width R v) := by
  rw [hc, hb]
  simp only [time, cap, elapsed, horizontal]
  ring

private theorem frame_position (right : Bool) (hb : b s = b r + k * (s-r)) :
    |(cap R right s (b s) (c s) v).2.1 - (cap R right r (b r) (c r) u).2.1| =
      |horizontal (width R u) (width R v) k v (s-r) + b r*(v-u)| := by
  rw [hb]
  cases right
  · rw [← abs_neg (horizontal _ _ _ _ _ + _)]
    congr 1
    simp only [cap, orient_false, horizontal]
    ring
  · congr 1
    simp only [cap, orient_true, horizontal]
    ring

theorem pair (hR : 0 < R) (hL : 0 < L) (hK : 0 < K) (hk : K*R < 1)
    (hc : ∀ t, HasDerivAt c (2 * b t) t)
    (hb : ∀ x y, |b x - b y| ≤ K * |x-y|) (hb₀ : b 0 = 0)
    (right : Bool) (hr : r ∈ Icc 0 L) (hs : s ∈ Icc 0 L)
    (hu : u ∈ Icc (-R) R) (hv : v ∈ Icc (-R) R) :
    let p := cap R right s (b s) (c s) v
    let q := cap R right r (b r) (c r) u
    (1-K*R)*(p.2.2-q.2.2)^2 ≤ 6 * Slice.square p q ∧
      |2*(time p-time q)| ≤ timeFactor R K L*(|p.2.1-q.2.1|+|p.2.2-q.2.2|) := by
  obtain ⟨k, e, hκ, he, h₁, h₂⟩ := arm_secant hK hc hb r s
  have hd : |s-r| ≤ L := abs_le.mpr ⟨by linarith [hr.1,hr.2,hs.1], by linarith [hr.1,hs.2]⟩
  have hb' := hb r 0
  rw [hb₀, sub_zero, sub_zero, abs_of_nonneg hr.1] at hb'
  have hr' := hb'.trans (mul_le_mul_of_nonneg_left hr.2 hK.le)
  have huv := abs_le.mpr hu
  have hvv := abs_le.mpr hv
  have hx : 0 ≤ width R u := Real.sqrt_nonneg _
  have hy : 0 ≤ width R v := Real.sqrt_nonneg _
  dsimp only
  constructor
  · rw [frame_square _ h₁ h₂]
    exact arm_quadratic hR hK hk huv hvv hx hy (width_circle huv) (width_circle hvv) hκ he (s-r)
  · rw [frame_time _ h₁ h₂, frame_position _ h₁]
    exact elapsed_le hR hL hK hk huv hvv hx hy (width_circle huv) (width_circle hvv)
      hκ he hr' rfl hd

end UniqueCFT.Geometry.Pulse.Arm
end
