module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Vector.Basic

/-! Norm holomorphy follows by taking the coordinate difference quotients
in the Schwartz topology before applying the vector distribution. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter
open scoped Topology

/-- The fixed-cutoff vector is holomorphic throughout the tube.
Spectral support enters only when taking boundary values. -/
theorem value_differentiableOn {m : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : Set (Fin m → ℝ)) (ho : IsOpen C) (hv : Convex ℝ C) (hc : IsCone C)
    (hs : IsSalientCone C) (T : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ] H) :
    DifferentiableOn ℂ (value C ho hv hc hs T) (SCV.TubeDomain C) := by
  refine SCV.osgood_lemma (SCV.tubeDomain_isOpen ho) _
    (value_continuousOn C ho hv hc hs T) ?_
  intro z hz j
  obtain ⟨d, hd⟩ := multiDimPsiZ_differenceQuotient_converges C ho hv hc hs z hz j
  let q := fun t : ℂ => t⁻¹ •
    (multiDimPsiZExt C ho hv hc hs (Function.update z j (z j + t)) -
      multiDimPsiZ C ho hv hc hs z hz)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 d) := by
    refine ((schwartz_withSeminorms ℝ (Fin m → ℝ) ℂ).tendsto_nhds q d).2 ?_
    intro p ε hε
    exact (hd p.1 p.2).eventually (Iio_mem_nhds hε)
  have hderiv : HasDerivAt (fun w => value C ho hv hc hs T (Function.update z j w))
      (T d) (z j) := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine ((T.continuous.tendsto d).comp hq).congr' ?_
    filter_upwards with t
    change T (q t) = _
    unfold q value
    rw [map_smul, map_sub, Function.update_eq_self, multiDimPsiZExt_eq C ho hv hc hs z hz]
  exact hderiv.differentiableAt

end StressTensor.IsingIII.OPE.Buffered.Tube
