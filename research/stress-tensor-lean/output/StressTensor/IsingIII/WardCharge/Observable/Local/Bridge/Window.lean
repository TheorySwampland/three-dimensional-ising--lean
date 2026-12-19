module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Bridge.Basic
public import StressTensor.IsingIII.WardCharge.Observable.Local.Current.Main
import OSReconstruction.SCV.SchwartzPartialEval
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Smooth coefficients of the displaced current define a continuous
family of Schwartz windows. A cutoff in the regulator is one near zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Bridge

open Filter OPE.Buffered.Tube QFTInfra.Foundation
open scoped Topology ContDiff

theorem smooth_offset (b : Bool) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => offset b p.1 p.2) := by
  apply contDiff_pi.mpr
  intro j
  unfold offset
  have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  fun_prop

/-- The moving coefficient may be any smooth complex-valued function
of the three complex displacement coordinates. -/
theorem moving_window (b : Bool) {u : Current.Test} (hu : HasCompactSupport ⇑u)
    {B : (Fin 3 → ℂ) → ℂ} (hB : ContDiff ℝ ∞ B)
    {G : Current.Test} (hG : ∀ w, G w = B (fun j => (w j : ℂ)) * u w) :
    ∃ g : ℝ → Current.Test, Tendsto g (𝓝[>] 0) (𝓝 G) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasCompactSupport ⇑(g ε) ∧
        ∀ w, g ε w = B (offset b ε w) * u w := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let U := fun p : ℝ × Point 2 => (χ p.1 : ℂ) * (B (offset b p.1 p.2) * u p.2)
  have hU : ContDiff ℝ ∞ U :=
    (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_fst)).mul
      ((hB.comp (smooth_offset b)).mul (u.smooth'.comp contDiff_snd))
  have hK : HasCompactSupport U := by
    refine HasCompactSupport.of_support_subset_isCompact
      (χ.hasCompactSupport.isCompact.prod hu.isCompact) ?_
    intro p hp
    change (χ p.1 : ℂ) * (B (offset b p.1 p.2) * u p.2) ≠ 0 at hp
    refine ⟨subset_tsupport _ ?_, subset_tsupport _
      (right_ne_zero_of_mul (right_ne_zero_of_mul hp))⟩
    exact fun hz => left_ne_zero_of_mul hp (by rw [hz, Complex.ofReal_zero])
  let Φ := hK.toSchwartzMap hU
  let g := SCV.schwartzPartialEval₁ Φ
  have he (ε : ℝ) (hε : χ ε = 1) (w : Point 2) : g ε w = B (offset b ε w) * u w := by
    change (χ ε : ℂ) * (B (offset b ε w) * u w) = _
    rw [hε, Complex.ofReal_one, one_mul]
  have h₀ : g 0 = G := by
    apply SchwartzMap.ext
    intro w
    have hoff : offset b 0 w = fun j => (w j : ℂ) := by
      funext j
      simp [offset]
    rw [he 0 χ.eventuallyEq_one.eq_of_nhds, hG, hoff]
  refine ⟨g, ?_, ?_⟩
  · rw [← h₀]
    exact ((SCV.continuous_schwartzPartialEval₁ Φ).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds χ.eventuallyEq_one]
    with ε (hε : χ ε = 1)
  refine ⟨?_, he ε hε⟩
  rw [show ⇑(g ε) = (fun w => B (offset b ε w)) * ⇑u from funext (he ε hε)]
  exact hu.mul_left

#check @smooth_offset
#print axioms smooth_offset
#check @moving_window
#print axioms moving_window

end StressTensor.IsingIII.WardCharge.Observable.Local.Bridge
end
