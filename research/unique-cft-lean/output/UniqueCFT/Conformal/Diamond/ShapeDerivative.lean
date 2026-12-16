module

public import UniqueCFT.Conformal.Diamond.Shape

/-! Width and group parameter are independent. A C¹ family of translated
tests differentiates on the fixed compact window, and its derivative
converges to the derivative of the zero-width orbit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Shape

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ × Point 2 → E} (w : Shape)

/-- Derivative with respect to the middle, group-time coordinate. -/
def velocity (F : ℝ × ℝ × Point 2 → E) (p : ℝ × ℝ × Point 2) : E :=
  fderiv ℝ F p (0, 1, 0)

theorem continuous_velocity (hf : ContDiff ℝ 1 F) : Continuous (velocity F) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasDerivAt_velocity (hf : ContDiff ℝ 1 F) (h t : ℝ) (z : Point 2) :
    HasDerivAt (fun s => F (h,s,z)) (velocity F (h,t,z)) t := by
  have hd : HasDerivAt (fun s : ℝ => (h,s,z)) (0,1,0) t :=
    (hasDerivAt_const t h).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd

theorem hasDerivAt_average_velocity (hf : ContDiff ℝ 1 F) (h : ℝ) :
    HasDerivAt (fun t => ∫ z, F (h,t,z) ∂w.μ) (∫ z, velocity F (h,0,z) ∂w.μ) 0 :=
  w.hasDerivAt_average (F := fun p => F (h, p)) (G := fun p => velocity F (h, p))
    (hf.continuous.comp (continuous_const.prodMk continuous_id))
    ((continuous_velocity hf).comp (continuous_const.prodMk continuous_id))
    (hasDerivAt_velocity hf h)

variable [CompleteSpace E]

/-- Any derivatives identified before the width limit approach the
common limiting derivative on the zero-width test family. -/
theorem tendsto_derivative (hf : ContDiff ℝ 1 F) {v : E} {u : ℝ → E}
    (hz : ∀ z, HasDerivAt (fun t => F (0,t,z)) v 0)
    (hd : ∀ᶠ h in 𝓝[>] (0 : ℝ), HasDerivAt (fun t => ∫ z, F (h,t,z) ∂w.μ) (u h) 0) :
    Tendsto u (𝓝[>] 0) (𝓝 v) := by
  have he (z : Point 2) : velocity F (0,0,z) = v :=
    (hasDerivAt_velocity hf 0 0 z).unique (hz z)
  have ht := w.tendsto_average (F := fun p => velocity F (p.1,0,p.2))
    ((continuous_velocity hf).comp (continuous_fst.prodMk
      (continuous_const.prodMk continuous_snd)))
  simp only [he, integral_const, probReal_univ, one_smul] at ht
  exact ht.congr' (hd.mono fun h hh => (w.hasDerivAt_average_velocity hf h).unique hh)

end UniqueCFT.Diamond.Shape
end
