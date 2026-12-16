module

public import UniqueCFT.Geometry.ArcCapShell
public import UniqueCFT.Geometry.LoopSweep

/-! Fixed-angle observation bounds after integration over the moving
sector. The unweighted cap mass is used only at a strictly positive
angle and may fail to be integrable at the contacts themselves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.LoopSweep

open MeasureTheory Real Set

variable {X : Type*}

/-- The quantity J*−P at one fixed interior cutoff. -/
def fixed (s : LoopSweep X) (b : ℝ) : ℝ := s.entropy.observable - s.interior b

/-- Half of the unweighted two-shell integral, with the same lever and
sector normalization as the pressure term P. -/
def shell (s : LoopSweep X) (b : ℝ) : ℝ :=
  8 * ∫ ψ in (3 * angleWidth)..(4 * angleWidth), (s.R + s.r) * (s.cap ψ).shell b

/-- Fixed-mesh positivity and integrability in the moving sector. -/
structure Controlled (s : LoopSweep X) : Prop where
  lever : 0 ≤ s.R + s.r
  positive : ∀ ψ ∈ Icc (3 * angleWidth) (4 * angleWidth), (s.cap ψ).Positive
  finite : ∀ b ∈ Ioc 0 π, ∀ ψ ∈ Icc (3 * angleWidth) (4 * angleWidth),
    (s.cap ψ).FiniteShell b
  middle : ∀ b ∈ Ioc 0 π, IntervalIntegrable (fun ψ => (s.cap ψ).interior b)
    volume (3 * angleWidth) (4 * angleWidth)
  shells : ∀ b ∈ Ioc 0 π, IntervalIntegrable (fun ψ => (s.cap ψ).shell b)
    volume (3 * angleWidth) (4 * angleWidth)

variable {s : LoopSweep X}

theorem Controlled.mono (h : s.Controlled) : MonotoneOn s.fixed (Ioc 0 π) := by
  intro a ha b hb hab
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 16)
  apply intervalIntegral.integral_mono_on (by linarith [angleWidth_pos])
    ((h.middle b hb).const_mul _) ((h.middle a ha).const_mul _)
  exact fun ψ hψ => mul_le_mul_of_nonneg_left
    (Cap.antitone (h.positive ψ hψ) (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb) hab) h.lever

theorem Controlled.increment (h : s.Controlled) {b : ℝ} (hb : b ∈ Ioc 0 π) :
    s.fixed b - s.fixed (b / 2) ≤ b * s.shell b := by
  have he : b / 2 ∈ Ioc 0 π := ⟨half_pos hb.1, (half_le_self hb.1.le).trans hb.2⟩
  have hu := (h.middle (b/2) he).sub (h.middle b hb)
  have ht := intervalIntegral.integral_mono_on
    (show 3 * angleWidth ≤ 4 * angleWidth by linarith [angleWidth_pos])
    hu ((h.shells b hb).const_mul (b / 2)) (fun ψ hψ =>
      Cap.shell_bound (h.positive ψ hψ) hb.1.le hb.2 (h.finite b hb ψ hψ))
  rw [intervalIntegral.integral_sub (h.middle _ he) (h.middle _ hb),
    intervalIntegral.integral_const_mul] at ht
  simp only [fixed, interior, shell, intervalIntegral.integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left ht h.lever]

end UniqueCFT.Geometry.LoopSweep
end
