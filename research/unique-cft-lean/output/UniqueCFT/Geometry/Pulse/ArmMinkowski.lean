module

public import UniqueCFT.Geometry.Pulse.SliceUnion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bound on twice the time difference controls the other null
coordinate. Together with the lower bound on the Minkowski square it
gives one common constant for the strict graph extension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge

def armTimeCost (δ M : ℝ) : ℝ := (1 + 4*M^2 + 4*M^4) * (6 / δ) + 4*M^2

theorem armTimeCost_pos {δ : ℝ} (hδ : 0 < δ) (M : ℝ) : 0 < armTimeCost δ M := by
  unfold armTimeCost
  positivity

theorem arm_time_bound {δ M u x q : ℝ} (hδ : 0 < δ)
    (hu : δ * u^2 ≤ 6 * (q*u + x^2)) (hq : |q| ≤ M*(|u| + |x|)) :
    ((u-q)/2)^2 ≤ armTimeCost δ M * (q*u + x^2) := by
  have hu' : u^2 ≤ 6 / δ * (q*u + x^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    exact hu
  have hp : (|u| + |x|)^2 ≤ 2*(u^2+x^2) := by
    have he := sq_nonneg (|u| - |x|)
    rw [sub_sq, sq_abs, sq_abs] at he
    rw [add_sq, sq_abs, sq_abs]
    linarith only [he]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [sq_abs, mul_pow] at hs
  have ht : q^2 ≤ (4*M^2 + 4*M^4)*u^2 + 4*M^2*(q*u+x^2) := by
    linarith only [hs.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg M)),
      sq_nonneg (q+2*M^2*u)]
  unfold armTimeCost
  have hz := mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 1 + 4*M^2 + 4*M^4)
  linarith only [ht, hz, sq_nonneg (u+q), sq_nonneg u, sq_nonneg q]

theorem arm_minkowski {R K M : ℝ} (hk : K*R < 1) (_hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : Point,
      (1-K*R)*(p.2.2-q.2.2)^2 ≤ 6*((p.1-q.1)*(p.2.2-q.2.2)+(p.2.1-q.2.1)^2) →
      |2*(time p-time q)| ≤ M*(|p.2.1-q.2.1|+|p.2.2-q.2.2|) →
      (time p-time q)^2 ≤ C*((p.1-q.1)*(p.2.2-q.2.2)+(p.2.1-q.2.1)^2) := by
  refine ⟨_, (armTimeCost_pos (sub_pos.mpr hk) (M+1)).le, ?_⟩
  intro p q hu ht
  have hq : |p.1-q.1| ≤ (M+1) * (|p.2.2-q.2.2| + |p.2.1-q.2.1|) := by
    rw [show p.1-q.1 = (p.2.2-q.2.2) - 2*(time p-time q) by unfold time; ring]
    refine (abs_sub _ _).trans ?_
    linarith only [ht, abs_nonneg (p.2.1-q.2.1)]
  rw [show time p - time q = ((p.2.2-q.2.2) - (p.1-q.1))/2 by unfold time; ring]
  exact arm_time_bound (sub_pos.mpr hk) hu hq

end UniqueCFT.Geometry.Pulse
end
