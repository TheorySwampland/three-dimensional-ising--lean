module

public import StressTensor.IsingIII.Deformation.Variation.Action
public import UniqueCFT.Conformal.Radial.Space
import StressTensor.IsingIII.WardCharge.Surface.Geometry
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! A single time interval for the motion of the two closed balls and
for the supports of every weighted pullback from the inner ball. -/

@[expose] public section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial (inside)
open Deformation.Variation (Motion)
open scoped Topology

variable {v : Fin 3 → RealTest} (B : Motion v)

/-- Joint continuity at time zero is uniform over a fixed closed ball. -/
theorem motion_bound {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, radius x ≤ a → radius (B.φ t x) < b := by
  have hk : IsCompact {x : Point 2 | radius x ≤ a} := by
    refine (isCompact_closedBall (0 : Point 2) a).of_isClosed_subset
      (isClosed_le Surface.radius_continuous continuous_const) ?_
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact (UniqueCFT.norm_le_euclidean_radius x).trans hx
  have ht : Continuous (fun z : ℝ × Point 2 => radius (B.φ z.1 z.2)) :=
    Surface.radius_continuous.comp B.smooth.continuous
  refine hk.eventually_forall_of_forall_eventually fun x hx => ?_
  exact (ht.tendsto (0, x)).eventually_lt_const (by rw [B.zero]; exact lt_of_le_of_lt hx hab)

/-- The multiplier in the deformation cannot enlarge the closed support
of the test pulled back by the homeomorphism. -/
theorem act_support_preimage (Δ t : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(B.act Δ t f hf) ⊆ (B.φ t) ⁻¹' tsupport ⇑f := by
  rw [← tsupport_comp_eq_preimage]
  exact tsupport_mul_subset_right (f := B.weight Δ t) (g := ⇑f ∘ B.φ t)

theorem motion_support
    (hadd : ∀ t s : ℝ, |t| + |s| < B.r → ∀ x, B.φ (t + s) x = B.φ t (B.φ s x))
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ B.r ∧ ∀ t : ℝ, |t| < δ →
      (∀ x, radius x ≤ 2 * r → radius (B.φ t x) < 9 * r / 4) ∧
      (∀ x, radius x ≤ r → radius ((B.φ t).symm x) < 2 * r) ∧
      ∀ (Δ : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f),
        tsupport ⇑f ⊆ inside r → tsupport ⇑(B.act Δ t f hf) ⊆ inside (2 * r) := by
  have h₁ := motion_bound B (show 2 * r < 9 * r / 4 by linarith)
  have h₂ := motion_bound B (show r < 2 * r by linarith)
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  refine ⟨min d (B.r / 2), lt_min hd (half_pos B.pos),
    (min_le_right _ _).trans (half_lt_self B.pos).le, ?_⟩
  intro t ht
  obtain ⟨htd, htr⟩ := lt_min_iff.mp ht
  have ht₁ : t ∈ ball (0 : ℝ) d := by rwa [mem_ball, Real.dist_eq, sub_zero]
  have ht₂ : -t ∈ ball (0 : ℝ) d := by rwa [mem_ball, Real.dist_eq, sub_zero, abs_neg]
  have he (x : Point 2) : (B.φ t).symm x = B.φ (-t) x := by
    apply (B.φ t).injective
    rw [Homeomorph.apply_symm_apply,
      ← hadd t (-t) (by rw [abs_neg]; linarith), add_neg_cancel, B.zero]
  have hback (x : Point 2) (hx : radius x ≤ r) : radius ((B.φ t).symm x) < 2 * r := by
    rw [he]
    exact (hb ht₂).2 x hx
  refine ⟨(hb ht₁).1, hback, ?_⟩
  intro Δ f hf hs x hx
  have hfx : radius (B.φ t x) < r := hs (act_support_preimage B Δ t f hf hx)
  change radius x < 2 * r
  simpa only [Homeomorph.symm_apply_apply] using hback (B.φ t x) hfx.le

end StressTensor.IsingIII.WardCharge.Observable.Flow
