module

public import UniqueCFT.Selection.Inner.Polygon.Feedback
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Explicit polygon orders for the angular feedback. For every arm
length v in (0,1] we take the ceiling of Q v⁻⁸, using the same Q for
the moment bound and the discarded-mask bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


/-- Uniform choice of the starting polygon order. -/
structure PolygonScale (K ρ : ℝ) (n₀ : ℕ) (Q : ℝ) : Prop where
  one : 1 ≤ Q
  start : (n₀ : ℝ) ≤ Q
  aperture : Q⁻¹ < ρ
  cost : 2 * K * Q ^ (-(1/2 : ℝ)) ≤ 1/2

variable {K ρ Q A v B p γ : ℝ} {n₀ : ℕ}

theorem exists_polygonScale (K : ℝ) (hρ : 0 < ρ) (n₀ : ℕ) :
    ∃ Q : ℝ, PolygonScale K ρ n₀ Q := by
  have hc : Tendsto (fun q : ℝ => 2*K * q ^ (-(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul (2*K)
  have he : ∀ᶠ q : ℝ in atTop, PolygonScale K ρ n₀ q := by
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (n₀:ℝ),
      tendsto_inv_atTop_zero.eventually_lt_const hρ,
      hc.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with q hq hn hq' hc'
    exact ⟨hq, hn, hq', hc'.le⟩
  exact he.exists

namespace PolygonScale

theorem pos (h : PolygonScale K ρ n₀ Q) : 0 < Q := zero_lt_one.trans_le h.one

/-- Integer polygon order. -/
def order (Q v : ℝ) := ⌈Q * v ^ (-(8:ℝ))⌉₊

/-- Aperture retained for the tip estimate. -/
def width (A Q v : ℝ) := (order Q v : ℝ) ^ (-(A+2))

theorem lower (Q v : ℝ) : Q * v ^ (-(8:ℝ)) ≤ (order Q v : ℝ) := Nat.le_ceil _

theorem order_ge (h : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1) :
    Q ≤ (order Q v : ℝ) := by
  have h₁ : 1 ≤ v ^ (-(8:ℝ)) := by
    simpa only [rpow_zero] using
      rpow_le_rpow_of_exponent_ge hv.1 hv.2 (by norm_num : -(8:ℝ) ≤ 0)
  exact (le_mul_of_one_le_right h.pos.le h₁).trans (lower Q v)

theorem order_large (h : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1) :
    n₀ ≤ order Q v ∧ v ^ (-(8:ℝ)) ≤ (order Q v : ℝ) :=
  ⟨Nat.cast_le.mp (h.start.trans (h.order_ge hv)),
    (le_mul_of_one_le_left (rpow_nonneg hv.1.le _) h.one).trans (lower Q v)⟩

theorem upper (h : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1) :
    (order Q v : ℝ) ≤ (2*Q) * v ^ (-(8:ℝ)) := by
  have hm : Q ≤ Q * v ^ (-(8:ℝ)) := by
    apply le_mul_of_one_le_right h.pos.le
    simpa only [rpow_zero] using
      rpow_le_rpow_of_exponent_ge hv.1 hv.2 (by norm_num : -(8:ℝ) ≤ 0)
  have ht := Nat.ceil_lt_add_one (h.pos.le.trans hm)
  unfold order
  linarith only [h.one, hm, ht]

theorem width_pos (h : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1) (A : ℝ) :
    0 < width A Q v :=
  rpow_pos_of_pos (h.pos.trans_le (h.order_ge hv)) _

theorem width_small (h : PolygonScale K ρ n₀ Q) (hv : v ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A) :
    width A Q v ≤ 1 ∧ width A Q v < ρ / (order Q v : ℝ) := by
  have hn := h.one.trans (h.order_ge hv)
  have hp := zero_lt_one.trans_le hn
  constructor
  · simpa only [width, rpow_zero] using
      rpow_le_rpow_of_exponent_le hn (by linarith : -(A+2) ≤ 0)
  rw [lt_div_iff₀ hp, width]
  have he : (order Q v : ℝ) ^ (-(A+2)) * order Q v = (order Q v : ℝ) ^ (-(A+2)+1) := by
    rw [rpow_add hp, rpow_one]
  rw [he]
  have hu := rpow_le_rpow_of_exponent_le hn (by linarith : -(A+2)+1 ≤ (-1:ℝ))
  rw [rpow_neg_one] at hu
  exact (hu.trans (inv_anti₀ h.pos (h.order_ge hv))).trans_lt h.aperture

end PolygonScale

end UniqueCFT.Selection.FiniteArm
end
