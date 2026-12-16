module

public import UniqueCFT.Conformal.Pressure.Upper.Result

/-! Lower semicontinuity of a finite entropy drop. Each integrand
difference is nonnegative, so pointwise convergence of the resolvents
suffices even without a common integrable bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra Approximation MeasureTheory Filter Set Geometry.Wedge Diamond.Domain
open scoped Topology ENNReal Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ψ ξ : H} {s : ℝ} {A : TubeAxis H}

theorem value_of_copies (hx : ξ ∈ copies M ψ) (Ω : H) (t : ℝ) :
    value M Ω ξ t = value M Ω ψ t := by
  unfold value FiniteChain.score
  refine iSup_congr fun X => ?_
  rw [hx.2 _ X.property, hx.2 _ (mul_mem (star_mem X.property) X.property)]

theorem D_of_copies (hx : ξ ∈ copies M ψ) (Ω : H) :
    D M Ω ξ = D M Ω ψ :=
  congrArg Kosaki.entropyIntegral (funext (value_of_copies hx Ω))

theorem finiteD_of_copies (hx : ξ ∈ copies M ψ) (hi : FiniteD M Ω ψ) :
    FiniteD M Ω ξ := by
  change IntegrableOn (Kosaki.integrand (value M Ω ξ)) (Ioi 0)
  rw [funext (value_of_copies hx Ω)]
  exact hi

namespace Upper

private def gapAt (M N : VonNeumannAlgebra H) (Ω ψ : H) (s t : ℝ) :=
  (Kosaki.integrand (value M Ω ψ) t - Kosaki.integrand (value N Ω ψ) t) / s

private theorem integrable_gapAt (hi : FiniteD M Ω ψ) (hj : FiniteD N Ω ψ) (s : ℝ) :
    IntegrableOn (gapAt M N Ω ψ s) (Ioi 0) := (hi.sub hj).div_const _

private theorem integral_gapAt (h : N ≤ M) (hi : FiniteD M Ω ψ) (hj : FiniteD N Ω ψ)
    (hs : 0 < s) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (gapAt M N Ω ψ s t)) =
      ENNReal.ofReal ((D M Ω ψ - D N Ω ψ) / s) := by
  have hp : 0 ≤ᵐ[volume.restrict (Ioi 0)] gapAt M N Ω ψ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (sub_nonneg.mpr (sub_le_sub (value_mono h Ω ψ ht) le_rfl)) hs.le
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gapAt hi hj s) hp]
  unfold gapAt value
  rw [integral_div, integral_sub hi hj]
  rfl

/-- Apply Fatou to the difference as a single positive integral.
The relative entropies of the approximants need not be bounded
separately. -/
theorem drop_fatou (h : N ≤ M) (hi : FiniteD M Ω ξ) (hj : FiniteD N Ω ξ)
    (hs : 0 < s) {v : ℕ → H} (hv : Tendsto v atTop (𝓝 ξ))
    (hc : Tendsto (fun n => cost A (v n)) atTop (𝓝 (cost A ξ)))
    (hb : ∀ n, FiniteD M Ω (v n) ∧ FiniteD N Ω (v n) ∧
      ENNReal.ofReal ((D M Ω (v n) - D N Ω (v n))/s) ≤ ENNReal.ofReal (2*π)*cost A (v n)) :
    ENNReal.ofReal ((D M Ω ξ - D N Ω ξ)/s) ≤ ENNReal.ofReal (2*π)*cost A ξ := by
  let f (n : ℕ) (t : ℝ) := ENNReal.ofReal (gapAt M N Ω (v n) s t)
  have hm (n : ℕ) : AEMeasurable (f n) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_gapAt (hb n).1 (hb n).2.1 s).aemeasurable.ennreal_ofReal
  have he : (fun t => ENNReal.ofReal (gapAt M N Ω ξ s t)) =ᵐ[volume.restrict (Ioi 0)]
      fun t => liminf (fun n => f n t) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' (P : VonNeumannAlgebra H) :
        Tendsto (fun n => Kosaki.integrand (value P Ω (v n)) t) atTop
          (𝓝 (Kosaki.integrand (value P Ω ξ) t)) :=
      (value_tendsto P Ω hv tendsto_const_nhds ht).sub_const _
    exact (ENNReal.tendsto_ofReal (((ht' M).sub (ht' N)).div_const s)).liminf_eq.symm
  have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2*π)) hc
    (Or.inr ENNReal.ofReal_ne_top)
  rw [← integral_gapAt h hi hj hs,lintegral_congr_ae he]
  refine (lintegral_liminf_le' hm).trans ?_
  rw [← hh.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  unfold f
  rw [integral_gapAt h (hb n).1 (hb n).2.1 hs]
  exact (hb n).2.2

end Upper
end UniqueCFT.Entropy.Pressure
end
