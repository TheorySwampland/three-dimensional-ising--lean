module

public import UniqueCFT.Entropy.Inner.Crown.SweepSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In coordinates adapted to a fixed tangency, rotate the supporting
line by d/(4N) towards the point under test. This gives the quadratic
clearance needed by both guard strips. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Real Set UniqueCFT.Geometry.Polygon

variable {n : ℕ} {N b e r u : ℝ} {g : Layout} {z : ℂ}

private theorem Track.tilt (h : g.Track n N b e) (hr : r ∈ Icc b e) (hz : z ∈ g.body n r)
    (j : Bool) (hu : |u| ≤ angle n) :
    sin u * g.along j z + cos u * (g.above j z + r) < r := by
  have ht : angle n + u ∈ Icc 0 (turn n) := by
    obtain ⟨hl,hh⟩ := abs_le.mp hu
    exact ⟨by linarith only [hl],by linarith only [hh,angle_turn n]⟩
  have hs := h.support hr hz j ht
  rw [sin_add,cos_add,← h.sine,← h.cosine] at hs
  rw [along,above,offset]
  linarith only [hs,congrArg (fun x => r*cos u*x) g.unit]

private theorem Track.clearance (h : g.Track n N b e) (hr : r ∈ Icc b e)
    (hu : u = g.d / (4*N)) (hh : u ≤ π/2) :
    4*g.δ + r*(1-cos u) ≤ sin u * g.d := by
  have hp := h.positive
  have hu' : 0 < u := hu.symm ▸ div_pos g.d_pos (by positivity)
  have hc : 1-cos u ≤ u^2/2 := by linarith only [one_sub_sq_div_two_le_cos (x := u)]
  have hs : 1/2 * u ≤ sin u :=
    (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four] : 1/2*π ≤ 2)) hu'.le).trans
      (mul_le_sin hu'.le hh)
  have h₁ : r*(1-cos u) ≤ 2*N*(u^2/2) :=
    mul_le_mul (hr.2.trans h.stop) hc (sub_nonneg.mpr (cos_le_one _)) (by positivity)
  refine (add_le_add le_rfl h₁).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs g.d_pos.le))
  rw [h.guard,hu]
  field_simp
  linarith only [sq_nonneg g.d]

theorem Track.guard_below (h : g.Track n N b e) (hr : r ∈ Icc b e) (hz : z ∈ g.body n r)
    (j : Bool) :
    g.above j z < 0 ∧ (g.d ≤ |g.along j z| → g.above j z ≤ -4*g.δ) := by
  obtain ⟨ha,hb,_⟩ := angle_bounds h.large
  have hb₀ := h.tilt hr hz j (u := 0) (by simpa only [abs_zero] using ha.le)
  rw [sin_zero,cos_zero,zero_mul,zero_add,one_mul] at hb₀
  have hneg : g.above j z < 0 := by linarith only [hb₀]
  refine ⟨hneg,fun hd => ?_⟩
  let u := g.d / (4*N)
  have hp := h.positive
  have hu : 0 < u := div_pos g.d_pos (by positivity)
  have hs : u ≤ angle n := by
    rw [show u = g.d / (4*N) from rfl,div_le_iff₀ (by positivity),h.width]
    linarith only [depth_sine h.large hp,mul_le_mul_of_nonneg_left (sin_le ha.le) hp.le,
      depth_pos h.large hp]
  have ht : sin u * |g.along j z| + cos u * (g.above j z + r) < r := by
    rcases le_total 0 (g.along j z) with h₁|h₁
    · rw [abs_of_nonneg h₁]
      exact h.tilt hr hz j (by rwa [abs_of_pos hu])
    · rw [abs_of_nonpos h₁,mul_neg,← neg_mul,← sin_neg,← cos_neg u]
      exact h.tilt hr hz j (by rwa [abs_neg,abs_of_pos hu])
  have hc := h.clearance hr (show u = g.d / (4*N) from rfl) (hs.trans hb)
  have hg := mul_le_mul_of_nonneg_left hd
    (sin_nonneg_of_nonneg_of_le_pi hu.le ((hs.trans hb).trans (half_le_self pi_pos.le)))
  have ha' := mul_le_mul_of_nonpos_right (cos_le_one u) hneg.le
  linarith only [hc,hg,ha',ht]

end UniqueCFT.Geometry.Crown.Layout
end
