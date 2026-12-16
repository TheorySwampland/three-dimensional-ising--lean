module

public import UniqueCFT.Lattice.Narrow.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A square-root loss in the number of patches consumes half a power
of the physical width. Strict sliding makes the residual exponent positive. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Power

open Filter Real
open scoped Topology

variable (p : Power) {D s L : ℝ}

def cost (L D : ℝ) : ℝ := 2 * √(L + D) * p.C * (3 / D) ^ p.α

theorem cost_pos (hL : 0 ≤ L) (hD : 0 < D) : 0 < p.cost L D := by
  have := p.hC
  unfold cost
  positivity

theorem residual_pos : 0 < p.α - 1 / 2 := sub_pos.mpr p.hα

theorem cost_bound {m : ℕ} (hs : 0 < s) (hD : 0 < D)
    (hsmall : 3 * (p.b : ℝ) * s ≤ D) (hm : (m : ℝ) * s ≤ L + s) :
    2 * √(m : ℝ) * (p.C * (3 * s / D) ^ p.α) ≤
      p.cost L D * s ^ (p.α - 1 / 2) := by
  have hb : (2 : ℝ) ≤ p.b := by exact_mod_cast p.hb
  have hsd : s ≤ D := by nlinarith
  have hh := sqrt_le_sqrt (hm.trans (add_le_add le_rfl hsd))
  have hC := p.hC
  have hα := sqrt_pos.mpr hs
  calc
    _ = 2 * √(m * s) * p.C * (3 / D) ^ p.α * s ^ (p.α - 1 / 2) := by
      rw [show 3 * s / D = 3 / D * s by ring, Real.mul_rpow (by positivity) hs.le,
        Real.rpow_sub hs, ← sqrt_eq_rpow, sqrt_mul (Nat.cast_nonneg _)]
      field_simp
    _ ≤ _ := by
      unfold cost
      gcongr

theorem tendsto_cost {X : Type*} {l : Filter X} {w : X → ℝ}
    (h : Tendsto w l (𝓝 0)) (L D : ℝ) :
    Tendsto (fun i => p.cost L D * w i ^ (p.α - 1 / 2)) l (𝓝 0) := by
  have he := ((Real.continuous_rpow_const p.residual_pos.le).tendsto 0).comp h
  rw [zero_rpow p.residual_pos.ne'] at he
  simpa only [mul_zero, Function.comp_apply] using he.const_mul (p.cost L D)

theorem eventually_small {X : Type*} {l : Filter X} {w : X → ℝ}
    (h : Tendsto w l (𝓝 0)) (hD : 0 < D) :
    ∀ᶠ i in l, 3 * (p.b : ℝ) * w i ≤ D := by
  have ht := h.const_mul (3 * (p.b : ℝ))
  rw [mul_zero] at ht
  exact ht.eventually_le_const hD

end UniqueCFT.Narrow.Power
end
