module

public import UniqueCFT.Entropy.Roll.Path
import Mathlib.Tactic.LinearCombination

/-! Only a genuine interior cap of the fixed-radius sweep can be newly
exposed by a shrinking terminal disk.  The estimate is exact on each
step and has no error proportional to the mesh size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Real Set Metric

variable {d r a b s t θ φ κ β : ℝ}

/-- Squared distance from the swept cap at θ to the later center at t. -/
theorem trace_dist (g : Gap d r) (hφ : φ ∈ Icc 0 π) (θ t : ℝ) :
    dist (tracePoint d r θ (capRadius d r φ)) (orbit d t) ^ 2 =
      r ^ 2 + 2*d*(d + r*cos φ)*(1 - cos (t-θ)) - 2*d*r*sin φ*sin (t-θ) := by
  have ha := (g.cap_aperture φ).2
  have hb := g.cap_sin hφ
  rw [tracePoint, radius_distance (g.cap_pos _),
    show θ + aperture d r (capRadius d r φ) - t = aperture d r (capRadius d r φ) - (t-θ)
      by ring, cos_sub, g.cap_sq]
  linear_combination -2*d*cos (t-θ)*ha - 2*d*sin (t-θ)*hb

theorem trace_lower (g : Gap d r) (hφ : φ ∈ Icc 0 π) (hθ : θ ≤ t) :
    r ^ 2 - 2*d*r*sin φ*(t-θ) ≤
      dist (tracePoint d r θ (capRadius d r φ)) (orbit d t) ^ 2 := by
  have ha : 0 ≤ d + r*cos φ := by
    linarith only [g.inner_pos, mul_le_mul_of_nonneg_left (neg_one_le_cos φ) g.pos.le]
  have hb : 0 ≤ 2*d*(d + r*cos φ)*(1 - cos (t-θ)) :=
    mul_nonneg (mul_nonneg (mul_pos two_pos g.large).le ha) (sub_nonneg.mpr (cos_le_one _))
  have hc := mul_nonneg (mul_pos (mul_pos two_pos g.large) g.pos).le
    (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2)
  have he : sin (t-θ) ≤ t-θ := (le_abs_self _).trans
    (abs_sin_le_abs.trans_eq (abs_of_nonneg (sub_nonneg.mpr hθ)))
  rw [trace_dist g hφ]
  linarith only [hb, mul_le_mul_of_nonneg_left he hc]

theorem trace_fast (g : Gap d r) (hφ : φ ∈ Icc 0 π) (hk : 0 < κ) (hθ : θ ∈ Ico s t)
    (hz : tracePoint d r θ (capRadius d r φ) ∈ ball (orbit d t) (r - κ*d*(t-s))) :
    κ / 2 < sin φ := by
  have ht : 0 < t-s := sub_pos.mpr (hθ.1.trans_lt hθ.2)
  have hp := mul_pos (mul_pos hk g.large) ht
  have hu := mem_ball.mp hz
  have hv : 0 < r - κ*d*(t-s) := dist_nonneg.trans_lt hu
  have hh := (trace_lower g hφ hθ.2.le).trans_lt ((sq_lt_sq₀ dist_nonneg hv.le).mpr hu)
  have hx := mul_le_mul_of_nonneg_left (sub_le_sub_left hθ.1 t)
    (mul_nonneg (mul_pos (mul_pos two_pos g.large) g.pos).le
      (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2))
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos (mul_pos two_pos g.large) g.pos) ht).le
  linarith only [hh, hx, mul_pos hp hv]

theorem interior_of_fast (hφ : φ ∈ Icc 0 π) (hb : β ≤ κ) (h : κ / 2 < sin φ) :
    φ ∈ Ioo (β / 2) (π - β / 2) := by
  have ht : sin φ ≤ φ := (le_abs_self _).trans
    (abs_sin_le_abs.trans_eq (abs_of_nonneg hφ.1))
  have hu : sin (π - φ) ≤ π - φ := (le_abs_self _).trans
    (abs_sin_le_abs.trans_eq (abs_of_nonneg (sub_nonneg.mpr hφ.2)))
  rw [sin_pi_sub] at hu
  exact ⟨by linarith, by linarith⟩

theorem trace_interior (g : Gap d (radius d r κ b s)) (hφ : φ ∈ Icc 0 π)
    (hk : 0 < κ) (hβ : β ≤ κ) (hθ : θ ∈ Ico s t)
    (he : d * (t-s) ≤ radius d r κ b s - r)
    (hz : tracePoint d (radius d r κ b s) θ (capRadius d (radius d r κ b s) φ) ∈
      body d r κ a b t \ body d r κ a b s) :
    φ ∈ Ioo (β / 2) (π - β / 2) := by
  apply interior_of_fast hφ hβ
  apply trace_fast g hφ hk hθ
  rw [← radius_sub d r κ b s t, sub_sub_cancel]
  exact (fresh g.large he hz).1

end UniqueCFT.Entropy.Sweep.Roll
end
