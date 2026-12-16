module

public import UniqueCFT.Selection.Loop.RollSample
public import UniqueCFT.Lattice.Roll.ForwardUniform
import Mathlib.Tactic.Linarith

/-! Simultaneous domination of all variable-duration readings. The
actual upper bound is a single finite-arm budget obtained from the
full-measure set of good lattice radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Set Real MeasureTheory Metric Filter Geometry.Roll Entropy Entropy.Sweep
open Entropy.Sweep.Inner.Saturation QFTModel.Ising3D

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω]
  {Q : AngularProbe P Ω} {a : RollPoint} {h C x κ k : ℝ}
  {ν : CriticalState} {t : ℕ → ℝ} {q : ℝ → ℝ → ℝ}

theorem front_uniform_read (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r)
    (Q : AngularProbe P Ω) (hx : x ∈ Ioc 0 (1/32)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ a : RollPoint, OnArc a →
      ∀ k ≥ 0, ∀ h : ℝ, 0 ≤ runLength Q h a → k+runLength Q h a ≤ x/2 →
        ‖Q.frontRead (planeEntropy ν) (t n) x k h a‖ ≤ D := by
  obtain ⟨D,hD,hu⟩ := roll_uniform hg hx
  refine ⟨D,hD,?_⟩
  filter_upwards [hu] with n hn a ha k hk h hh hb
  have hk' : k ≤ 1 := by linarith only [hh,hb,hx.2]
  have hd' : 0 < distanceRatio a := by linarith only [ha.ratio.1]
  have hv : |-x| ≤ 1/32 := by rw [abs_neg,abs_of_pos hx.1]; exact hx.2
  have hm := Roll.Front.window_frontSweep hd' hk' (runLength Q h a)
  have he := front_gap ha.ratio ha.phase.2 ⟨hx.1,by linarith only [hx.2]⟩ hk hb
  have hp : 0 ≤ Q.frontRead (planeEntropy ν) (t n) x k h a :=
    Curve.reading_nonneg (planeStripEntropy ν).submod (mul_pos (exp_pos _) ha.pos)
      (window_ball 0 1) (hm.sdiff (window_closedBall 0 1))
      (Roll.extend_window ha.ratio hv _) (he.mono subset_closure subset_closure)
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  exact hn _ ha.1.1 _ ha.radius _ ha.ratio _ ha.phase.2 k hk _ hb

theorem straight_uniform_read (hg : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), AtRadius ν t q r)
    (Q : AngularProbe P Ω) (hκ : κ ∈ Ioc 0 1) (hx : x ∈ Ioc 0 (κ/2048)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ a : RollPoint, OnArc a →
      ∀ h : ℝ, runLength Q h a ≤ x/2 →
        ‖Q.linearRead (planeEntropy ν) (t n) x κ h a‖ ≤ D := by
  obtain ⟨D,hD,hu⟩ := linear_uniform hg hκ
  refine ⟨D,hD,?_⟩
  filter_upwards [hu] with n hn a ha h hb
  have hv : |x| ≤ 1/32 := by rw [abs_of_pos hx.1]; linarith only [hx.2,hκ.2]
  have hm := Geometry.Roll.Linear.window_swept 1 hκ.1.le (runLength Q h a)
  have he := linear_gap (h := runLength Q h a) ha.ratio ha.phase.2 hκ hx
  have hp : 0 ≤ Q.linearRead (planeEntropy ν) (t n) x κ h a :=
    Curve.reading_nonneg (planeStripEntropy ν).submod (mul_pos (exp_pos _) ha.pos)
      (window_ball 0 1) (hm.sdiff (window_closedBall 0 1))
      (Roll.extend_window ha.ratio hv _) (he.mono subset_closure subset_closure)
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  exact hn _ ha.1.1 _ ha.radius _ ha.ratio _ ha.phase.2 _ hx _ hb

end UniqueCFT.Selection.Loop
end
