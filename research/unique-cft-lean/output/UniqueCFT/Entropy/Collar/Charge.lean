module

public import UniqueCFT.Entropy.Collar.Wing
public import UniqueCFT.Entropy.Contact.Fractional
public import UniqueCFT.Entropy.Contact.Seam
public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Entropy.Pulse.Platform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge of two parabolic wings at a round cut. The same projective
frame preserves the conditioning disk, sends the entire rear wing
to one arm, and sends a thin front wing to a proportionally shorter arm.
All comparisons are made before passing to real values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Chart

open Entropy.Sweep Entropy.PulseWord.Algebra Set Metric Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {U V : Set ℂ} {r a b K h : ℝ}

theorem Scale.charge_le (s : Scale r a b K)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hf : PlanarFractional Ω M)
    (hu : IsOpen U) (hv : IsOpen V) (hU : Bornology.IsBounded U) (hV : Bornology.IsBounded V)
    (hh : 0 < h) (hl : U ⊆ rear r b K) (hr : V ⊆ front r b K h) :
    Curve.charge Ω M (ball 0 r) U V ≤ cutContact Ω M 1 0 (span b K) (h*span b K) := by
  have he := hf.charge hΩ (determinant_ne s.radius s.pos s.size)
    isOpen_ball hu hv isBounded_ball hU hV
    (s.regular_on (hl.trans (rear_window _ _ _)) (hr.trans (front_window _ _ _ _)))
  let f := move r a b
  change Curve.charge Ω M (f '' ball 0 r) (f '' U) (f '' V) =
    Curve.charge Ω M (ball 0 r) U V at he
  have hx : f '' U ⊆ leftArm 1 (span b K) := (image_mono hl).trans s.image_rear
  have hy : f '' V ⊆ rightArm 1 (h * span b K) := (image_mono hr).trans (s.image_front hh)
  have hd : Apart (M (ball 0 1)) (M (rightArm 1 (h * span b K))) :=
    hm.locality (by
      simpa only [diskAt_zero,rightAt_zero] using disjoint_disk_right 1 0 (h * span b K))
  have hq := hd.join_left
    (hm.locality (left_right_disjoint 1 s.span_pos.le (mul_pos hh s.span_pos).le))
  have hb : f '' ball 0 r = ball 0 1 := image_disk s.radius s.pos s.size
  rw [← he,hb,← Curve.charge_arm]
  exact (chargeAt_mono _ _ _ (hm.isotone hy)).trans
    (chargeAt_le_of_interval hΩ le_rfl (join_mono le_rfl (hm.isotone hx)) hd hq)

theorem eventually_scale (hr : 0 < r) (hK : 0 ≤ K) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), Scale r (b*(K+1)) b K := by
  have ht : Tendsto (fun b : ℝ => 4*(b*(K+1))*b*K) (𝓝[>] 0) (𝓝 0) := by
    have hm : Continuous (fun b : ℝ => 4*(b*(K+1))*b*K) := by fun_prop
    simpa only [zero_mul,mul_zero] using hm.continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [ht.eventually_lt_const zero_lt_one,self_mem_nhdsWithin]
    with b hs (hb : 0 < b)
  exact ⟨hr,hb,hK,by linarith only [hb],hs⟩

end UniqueCFT.Geometry.Collar.Chart
end
