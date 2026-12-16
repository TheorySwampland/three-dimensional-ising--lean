module

public import UniqueCFT.Analysis.Modular.Logarithm.Spectral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The modular matrix coefficient is the Fourier transform of the
spectral distribution of the negative logarithm, with the normalization
of the modular group built into its frequency. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open MeasureTheory Set Complex Filter
open scoped Real Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E)

/-- The diagonal complex calculus follows by taking real and imaginary
parts before applying the real calculus. -/
theorem inner_lift_integral (f : C(Axis, ℂ)) {g : ℝ → ℂ} (hg : ContinuousOn g Axis)
    (he : ∀ s : Axis, f s = g s.val) :
    ⟪x, lift S f x⟫_ℂ = ∫ s, g s.val ∂spectral S x := by
  let r : C(Axis, ℂ) := ⟨fun s => ((g s.val).re : ℂ),
    continuous_ofReal.comp (continuous_re.comp hg.domRestrict)⟩
  let b : C(Axis, ℂ) := ⟨fun s => ((g s.val).im : ℂ),
    continuous_ofReal.comp (continuous_im.comp hg.domRestrict)⟩
  have hr : ContinuousOn (fun s => (g s).re) Axis := continuous_re.comp_continuousOn hg
  have hb : ContinuousOn (fun s => (g s).im) Axis := continuous_im.comp_continuousOn hg
  have hf : f = r + I • b := by
    ext s
    change f s = (g s.val).re + I * (g s.val).im
    rw [he, mul_comm I, re_add_im]
  have hi : Integrable (fun s => g s.val) (spectral S x) :=
    (hg.mono (spectrum_transform S)).domRestrict.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hf, map_add, map_smul, lift_real S hr (fun _ => rfl), lift_real S hb (fun _ => rfl),
    add_apply, smul_apply, inner_add_right, inner_smul_right, inner_real_cfc S x hr,
    inner_real_cfc S x hb, mul_comm I]
  exact integral_re_add_im hi

/-- The real angular frequency for the time convention of motion. -/
def angular (s : ℝ) : ℝ := -logRatio s / (2 * π)

theorem frequency_eventually {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∀ᶠ n in atTop, frequency n s = angular s := by
  have ht : Tendsto (fun n => 2 * threshold n) atTop (𝓝 0) := by
    simpa using threshold_tendsto.const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds hs),
    ht.eventually (gt_mem_nhds (sub_pos.mpr hs'))] with n h₁ h₂
  exact frequency_of_middle (n := n) (s := s) (by
    rw [middle, edge_zero h₁.le, edge_zero h₂.le, zero_add, sub_zero]
    exact one_ne_zero)

theorem norm_phase (t a : ℝ) : ‖Complex.exp (t * (I * a))‖ = 1 := by
  rw [mul_comm I, ← mul_assoc, ← ofReal_mul, norm_exp_ofReal_mul_I]

theorem motion_integral (t : ℝ) :
    ⟪x, motion S t x⟫_ℂ =
      ∫ s, Complex.exp (t * (I * angular s.val)) ∂spectral S x := by
  let f (n : ℕ) (s : ℝ) := Complex.exp (t * (I * frequency n s))
  have hf (n : ℕ) : Continuous (f n) := by unfold f; fun_prop
  have he (n : ℕ) : ⟪x, approx S n t x⟫_ℂ = ∫ s, f n s.val ∂spectral S x := by
    rw [← lift_phase]
    exact inner_lift_integral S x _ (hf n).continuousOn (phaseMap_apply n t)
  have ht : Tendsto (fun n => ∫ s, f n s.val ∂spectral S x) atTop
      (𝓝 (⟪x, motion S t x⟫_ℂ)) :=
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (tendsto_orbit S t x)).congr he
  refine tendsto_nhds_unique ht
    (tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((hf n).comp continuous_subtypeVal).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun _ => (norm_phase _ _).le) ?_)
  filter_upwards [spectral_interior S x] with s hs
  exact tendsto_const_nhds.congr' ((frequency_eventually hs.1 hs.2).mono fun n hn => by
    simp only [f, hn])

end UniqueCFT.Modular.Logarithm
end
