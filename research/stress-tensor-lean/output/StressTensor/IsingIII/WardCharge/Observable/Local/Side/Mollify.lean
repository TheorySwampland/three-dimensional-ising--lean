module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Average
public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Boundary
import NonzeroQFT.EuclideanTranslationTest
import OSReconstruction.SCV.LocalContinuousEOW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real translates of the averaging kernel converge in Schwartz
space. Thus the common distributional edge of the two branches gives
a continuous edge for each fixed average. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Filter MeasureTheory Complex Metric
open scoped Topology SchwartzMap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_schwartz_shift)

variable {G : ℂ → ℂ} {R : ℝ} {b : ContDiffBump (0 : ℝ)}

private def kernel (b : ContDiffBump (0 : ℝ)) : 𝓢(ℝ, ℂ) :=
  let hc : HasCompactSupport (fun t => (b.normed volume t : ℂ)) :=
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  hc.toSchwartzMap (ofRealCLM.contDiff.comp b.contDiff_normed)

private theorem average_horizontal (G : ℂ → ℂ) (b : ContDiffBump (0 : ℝ)) (z : ℂ) :
    average G b z =
      ∫ t : ℝ, G ((t : ℂ) + z.im * I) * (kernel b).compSubConstCLM ℝ z.re t := by
  let F := fun t : ℝ => G ((t : ℂ) + z.im * I) * (kernel b).compSubConstCLM ℝ z.re t
  rw [← integral_add_right_eq_self F z.re]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [F]
  rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, ofReal_add,
    add_assoc (t : ℂ), re_add_im, add_comm (t : ℂ)]
  rfl

private theorem glue (hr : 0 < R) (hg : DifferentiableOn ℂ G (offAxis R))
    {L : ℝ → ℂ} (hl : Continuous L)
    (ht : ∀ x : ℝ, |x| < R →
      Tendsto G (𝓝[{z : ℂ | z.im ≠ 0}] (x : ℂ)) (𝓝 (L x))) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 R) ∧ ∀ z ∈ offAxis R, H z = G z := by
  let F := fun z : ℂ => if z.im = 0 then L z.re else G z
  have he (z : ℂ) (hz : z.im ≠ 0) : F z = G z := ite_eq_right hz
  have hf : DifferentiableOn ℂ F (offAxis R) := hg.congr fun z hz => he z hz.2
  have hw : ball (((-R + R) / 2 : ℝ) : ℂ) ((R - -R) / 2) = ball 0 R := by
    congr 1 <;> push_cast <;> ring
  have ht' (x : ℝ) (hx : -R < x) (hx' : x < R) :
      Tendsto F (𝓝[{z : ℂ | z.im ≠ 0}] (x : ℂ)) (𝓝 (F x)) := by
    rw [show F x = L x by simp [F]]
    refine (ht x (abs_lt.mpr ⟨hx, hx'⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (he z hz).symm
  obtain ⟨U, H, _, _, _, _, hH, hu, hl', hs⟩ :=
    SCV.local_edge_of_the_wedge_1d (-R) R (by linarith) F F
      (by
        rw [hw]
        refine hf.mono fun z hz => ⟨?_, ne_of_gt (show 0 < z.im from hz.2)⟩
        simpa only [mem_ball, dist_zero_right] using hz.1)
      (by
        rw [hw]
        refine hf.mono fun z hz => ⟨?_, ne_of_lt (show z.im < 0 from hz.2)⟩
        simpa only [mem_ball, dist_zero_right] using hz.1)
      (fun x hx hx' => (ht' x hx hx').mono_left
        (nhdsWithin_mono _ fun z hz => ne_of_gt (show 0 < z.im from hz)))
      (fun x hx hx' => (ht' x hx hx').mono_left
        (nhdsWithin_mono _ fun z hz => ne_of_lt (show z.im < 0 from hz)))
      (fun _ _ _ => rfl)
      (by
        intro x _ _
        rw [show F x = L x by simp [F]]
        refine (((hl.comp continuous_re).tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z.im = 0)
        exact (ite_eq_left hz).symm)
  rw [hw] at hs
  refine ⟨H, hH.mono hs, fun z hz => ?_⟩
  have hzu : z ∈ U := hs (by simpa only [mem_ball, dist_zero_right] using hz.1)
  rcases lt_or_gt_of_ne hz.2 with hn | hp
  · exact (hl' z ⟨hzu, hn⟩).trans (he z hz.2)
  exact (hu z ⟨hzu, hp⟩).trans (he z hz.2)

/-- Smoothing along the real direction gives a holomorphic function on
the entire half-sized disk, with the prescribed values off the axis. -/
theorem Regular.average_extension (h : Regular G R) (hg : DifferentiableOn ℂ G (offAxis R))
    (hb : b.rOut ≤ R / 4) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 (R / 2)) ∧
      ∀ z ∈ offAxis (R / 2), H z = average G b z := by
  obtain ⟨S, hS⟩ := h.moving hg
  have hshift := continuous_schwartz_shift (kernel b)
  refine glue (half_pos h.pos) (average_holomorphic hg hb) (S.continuous.comp hshift) ?_
  intro x hx
  let l := 𝓝[{z : ℂ | z.im ≠ 0}] (x : ℂ)
  have hr : Tendsto re l (𝓝 x) := (continuous_re.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
  have hi : Tendsto im l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, self_mem_nhdsWithin⟩
    exact (continuous_im.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ z in l, ∀ t : ℝ, (kernel b).compSubConstCLM ℝ z.re t ≠ 0 →
      |t| ≤ 3 * R / 4 := by
    filter_upwards [hr.abs.eventually_lt_const hx] with z hz
    intro t ht
    have hn : b.normed volume (t - z.re) ≠ 0 := by
      intro h₀
      apply ht
      change (b.normed volume (t - z.re) : ℂ) = 0
      rw [h₀, ofReal_zero]
    have hh := bump_radius (b := b) (t := t - z.re) (subset_tsupport _ hn)
    have ha := abs_add_le (t - z.re) z.re
    rw [sub_add_cancel] at ha
    linarith only [ha, hh, hb, hz]
  refine (hS hi ((hshift.tendsto x).comp hr) hs).congr ?_
  exact fun z => (average_horizontal G b z).symm

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end
