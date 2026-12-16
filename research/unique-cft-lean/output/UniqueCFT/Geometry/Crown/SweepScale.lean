module

public import UniqueCFT.Geometry.Crown.Coordinate
public import UniqueCFT.Geometry.Polygon.Parameter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two tangencies are kept fixed for a full interval of radii.
Even at the shortest permitted spacing between them the two small
disks have a large margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown

open Real Set Polygon

variable {n : ℕ} {N X : ℝ}

def angle (n : ℕ) := (π / 2) / (n : ℝ)
def cut (n : ℕ) := (π / 4) / (n : ℝ)
def depth (n : ℕ) (N : ℝ) := N / (1000 * (n:ℝ))

theorem angle_turn (n : ℕ) : angle n = turn n / 2 := by unfold angle turn; ring

theorem cut_angle (n : ℕ) : cut n = angle n / 2 := by unfold cut angle; ring

theorem cast_large (hn : 256 ≤ n) : (256:ℝ) ≤ n := by exact_mod_cast hn

theorem angle_bounds (hn : 256 ≤ n) :
    0 < angle n ∧ angle n ≤ π/2 ∧ angle n ≤ 1/16 := by
  have hp := (by norm_num : (0:ℝ) < 256).trans_le (cast_large hn)
  rw [angle]
  refine ⟨div_pos pi_div_two_pos hp, ?_, ?_⟩
  · exact div_le_self pi_div_two_pos.le (by linarith only [cast_large hn])
  · rw [div_le_iff₀ hp]
    linarith only [pi_lt_four,cast_large hn]

theorem sine_lower (hn : 256 ≤ n) : 1/(n:ℝ) ≤ sin (angle n) := by
  obtain ⟨ha,hb,_⟩ := angle_bounds hn
  refine le_trans ?_ (mul_le_sin ha.le hb)
  rw [angle,← mul_div_assoc, show 2 / π * (π / 2) = 1 by field_simp]

theorem depth_pos (hn : 256 ≤ n) (hN : 0 < N) : 0 < depth n N := by
  have hp := (by norm_num : (0:ℝ) < 256).trans_le (cast_large hn)
  unfold depth
  positivity

theorem depth_small (hn : 256 ≤ n) (hN : 0 < N) : 1000 * depth n N ≤ N := by
  have hp := (by norm_num : (0:ℝ) < 256).trans_le (cast_large hn)
  rw [depth, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (cast_large hn) hN.le,hN]

theorem depth_sine (hn : 256 ≤ n) (hN : 0 < N) :
    1000 * depth n N ≤ N * sin (angle n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sine_lower hn) hN.le)
  exact le_of_eq (by rw [depth]; ring)

def trialLayout (hn : 256 ≤ n) (hN : 0 < N) (hx : N*sin (angle n) ≤ X)
    (hX : X ≤ 2*N) : Layout where
  X := X
  d := depth n N
  δ := depth n N ^ 2 / (1000*N)
  s := sin (angle n)
  c := cos (angle n)
  R := 100*(n:ℝ)*N
  positive := div_pos (sq_pos_of_pos (depth_pos hn hN)) (by positivity)
  thin := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (depth_small hn hN) (depth_pos hn hN).le,
      mul_pos (depth_pos hn hN) hN]
  wide := by linarith only [depth_sine hn hN,hx,depth_pos hn hN]
  room := by
    linarith only [hX,depth_small hn hN,
      mul_le_mul_of_nonneg_right (cast_large hn) hN.le,hN]
  sine := (div_nonneg zero_le_one (Nat.cast_nonneg _)).trans (sine_lower hn)
  small := (sin_le (angle_bounds hn).1.le).trans (angle_bounds hn).2.2
  cosine := by
    obtain ⟨ha,_,hb⟩ := angle_bounds hn
    linarith only [one_sub_sq_div_two_le_cos (x := angle n),
      pow_le_pow_left₀ ha.le hb 2]
  upper := cos_le_one _
  unit := sin_sq_add_cos_sq _

namespace Layout

/-- The angle of the tangent and the interval of available radii. -/
structure Track (g : Layout) (n : ℕ) (N b e : ℝ) : Prop where
  large : 256 ≤ n
  positive : 0 < N
  start : N ≤ b
  ordered : b ≤ e
  stop : e ≤ 2*N
  valid : e*g.s ≤ g.X
  size : g.X ≤ 2*N
  sine : g.s = sin (angle n)
  cosine : g.c = cos (angle n)
  width : g.d = depth n N
  guard : g.δ = g.d^2/(1000*N)
  radius : g.R = 100*(n:ℝ)*N

variable {b e r : ℝ} {g : Layout}

theorem trial_track (hn : 256 ≤ n) (hN : 0 < N)
    (hx : N*sin (angle n) ≤ X) (hX : X ≤ 2*N)
    (hb : N ≤ b) (hbe : b ≤ e) (he : e ≤ 2*N) (h : e*sin (angle n) ≤ X) :
    (trialLayout hn hN hx hX).Track n N b e :=
  ⟨hn,hN,hb,hbe,he,h,hX,rfl,rfl,rfl,rfl,rfl⟩

theorem Track.pos (h : g.Track n N b e) (hr : r ∈ Icc b e) : 0 < r :=
  h.positive.trans_le (h.start.trans hr.1)

theorem Track.space (h : g.Track n N b e) (hr : r ∈ Icc b e) : r*g.s ≤ g.X :=
  (mul_le_mul_of_nonneg_right hr.2 g.sine).trans h.valid

theorem Track.small (h : g.Track n N b e) (hr : r ∈ Icc b e) : 1000 * g.d ≤ r :=
  h.width.symm ▸ (depth_small h.large h.positive).trans (h.start.trans hr.1)

end Layout
end UniqueCFT.Geometry.Crown
end
