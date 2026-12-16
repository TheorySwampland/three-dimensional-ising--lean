module

public import UniqueCFT.Geometry.Wedge.CornerLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scale factor forced by the corner group

The time variable is 2π times the modular time. Thus exp t is the
positive multiplicative boost parameter.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

def delay (t : ℝ) := Real.exp (-t) - 1

theorem delay_add (s t : ℝ) : delay (s+t) = Real.exp (-t) * delay s + delay t := by
  unfold delay
  rw [neg_add, Real.exp_add]
  ring

theorem delay_surj {x : ℝ} (hx : 0 ≤ x) : delay (-Real.log (x+1)) = x := by
  unfold delay
  rw [neg_neg, Real.exp_log (by linarith : 0 < x+1), add_sub_cancel_right]

namespace Flow

variable {G : Type*} [Group G] {A E : Flow G}

/-- Right multiplication by the profile ratio at time t. -/
def delayed (E : Flow G) (t : ℝ) : G := E (delay t)

theorem scale_of_delayed (h : ∀ s t,
    A (s+t) * E.delayed (s+t) = A s * E.delayed s * (A t * E.delayed t))
    (t z : ℝ) : A t * E z = E (Real.exp t * z) * A t := by
  have he (s : ℝ) : A t * E (Real.exp (-t) * delay s) = E (delay s) * A t := by
    have h₁ := h s t
    rw [A.add] at h₁
    simp only [delayed, delay_add, E.add, mul_assoc] at h₁
    have h₂ := mul_left_cancel h₁
    rw [← mul_assoc, ← mul_assoc] at h₂
    exact mul_right_cancel h₂
  have hp (x : ℝ) (hx : 0 ≤ x) : A t * E x = E (Real.exp t*x) * A t := by
    have h₁ := he (-Real.log (Real.exp t*x+1))
    rw [delay_surj (mul_nonneg (Real.exp_pos t).le hx), ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h₁
    exact h₁
  rcases le_total 0 z with hz | hz
  · exact hp _ hz
  · have hi := hp (-z) (neg_nonneg.mpr hz)
    rw [mul_neg, E.neg, E.neg] at hi
    apply mul_left_cancel (a := (E (Real.exp t*z))⁻¹)
    rw [← mul_assoc, ← hi, mul_assoc, inv_mul_cancel, mul_one,
      ← mul_assoc, inv_mul_cancel, one_mul]

end Flow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem StronglyContinuous.delayed {E : Flow (Motion H)} (h : StronglyContinuous E) :
    StronglyContinuous E.delayed :=
  fun x => (h x).comp (continuous_id.neg.rexp.sub continuous_const)

theorem scale_limit {A E : Flow (Motion H)} {V : ℕ → Flow (Motion H)}
    (h : ∀ n t z, A t * V n z = V n (Real.exp t*z) * A t)
    (hl : ∀ z, StrongLimit (fun n => V n z) Filter.atTop (E z)) (t z : ℝ) :
    A t * E z = E (Real.exp t*z) * A t := by
  have hc : StrongLimit (fun _ : ℕ => A t) Filter.atTop (A t) :=
    fun _ => tendsto_const_nhds
  have h₁ := hc.mul (hl z)
  simp only [h] at h₁
  exact h₁.unique ((hl _).mul hc)

end UniqueCFT.Geometry.Wedge
end
