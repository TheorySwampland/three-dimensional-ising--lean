module

public import UniqueCFT.Entropy.Splice.Inward.Track
public import UniqueCFT.Lattice.Loop.ContactReverseGate
public import UniqueCFT.Lattice.Curve.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A local model for the second opening. In its central strip the
old observation lies between two circular arcs. Only the upper
contact can meet either active probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Narrow

def capRadius (p : Track) := p.r/(curvature-1)

structure Vertical (p : Track) (B U V : Set ℂ) : Prop where
  left : Disjoint U B
  right : Disjoint V B
  gap : Disjoint U V
  base_curve : CurveCover (frontier B)
  left_curve : CurveCover (frontier U)
  right_curve : CurveCover (frontier V)
  bound : ∀ z ∈ closure (U ∪ B ∪ V), ‖z‖ ≤ 8*p.ρ
  locality : ∀ z : ℂ, |z.re| ≤ p.ρ/4 → (z ∈ closure (U ∪ B ∪ V) ↔
    |z.im| ≤ 4*p.ρ ∧ p.capRadius ≤ dist z (-pole p.capRadius) ∧ p.r-p.ρ ≤ dist z (pole p.r))
  inlet : ∀ z ∈ U, 0 < z.re
  outlet : ∀ z ∈ V, z.re < 0
  activity : ∀ z ∈ U ∪ V, |z.re| ≤ p.ρ/4 →
    z.re^2+z.im^2 ≤ 2*p.s*z.im ∧ z.im < p.ρ

variable (p : Track)

theorem cap_pos : 0 < p.capRadius := by
  unfold capRadius curvature
  exact div_pos p.rad (by norm_num)

theorem cap_large : 1024*p.ρ ≤ p.capRadius := by
  unfold capRadius
  rw [le_div_iff₀ (show 0 < curvature-1 by unfold curvature; norm_num)]
  have h := mul_le_mul_of_nonneg_right p.narrow p.rad.le
  have hx := mul_le_mul_of_nonneg_right p.inside (by unfold curvature; norm_num : 0 ≤ curvature)
  have hb := mul_pos p.pos p.rad
  unfold curvature at *
  linarith only [h,hx,hb,p.size]

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
