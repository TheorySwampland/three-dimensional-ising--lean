module

public import StressTensor.IsingIII.Deformation.Variation.Action
import OSReconstruction.SCV.SchwartzPartialEval
import UniqueCFT.Field.GNS.Parameter
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Strong differentiation of transported compact magnetic tests.
A cutoff in the time variable makes the whole family a single Schwartz
function on the product. Its time derivative then has continuous slices. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

/-- Joint smoothness and a common compact spatial support suffice to lift
a pointwise derivative at one time to the full Schwartz topology. -/
theorem test_quotient {F : ℝ → RealTest} {D : RealTest} {t : ℝ}
    (hs : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => F z.1 z.2))
    {K : Set (Point 2)} (hK : IsCompact K) (hc : ∀ s, tsupport ⇑(F s) ⊆ K)
    (hd : ∀ x, HasDerivAt (fun s => F s x) (D x) t) :
    Tendsto (fun s : ℝ => s⁻¹ • (F (t + s) - F t)) (𝓝[≠] 0) (𝓝 D) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let U := fun z : ℝ × Point 2 => b z.1 * F (t + z.1) z.2
  have hu : ContDiff ℝ ∞ U := (b.contDiff.comp contDiff_fst).mul
    (hs.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd))
  have huc : HasCompactSupport U := by
    refine HasCompactSupport.of_support_subset_isCompact
      (b.hasCompactSupport.isCompact.prod hK) ?_
    intro z hz
    change b z.1 * F (t + z.1) z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      hc _ (subset_tsupport _ (right_ne_zero_of_mul hz))⟩
  let Φ := huc.toSchwartzMap hu
  let Ψ := SchwartzMap.evalCLM ℝ (ℝ × Point 2) ℝ (1, (0 : Point 2))
    (SchwartzMap.fderivCLM ℝ _ _ Φ)
  let u := SCV.schwartzPartialEval₁ Φ
  let v := SCV.schwartzPartialEval₁ Ψ
  have hder (s : ℝ) (y : Point 2) : HasDerivAt (fun a => u a y) (v s y) s := by
    change HasDerivAt (fun a => Φ (a, y)) (Ψ (s, y)) s
    rw [show Ψ (s, y) = fderiv ℝ Φ (s, y) (1, 0) by
      simp only [Ψ, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]]
    exact (Φ.differentiable (s, y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
  have hlim := UniqueCFT.GNS.tendsto_parameter_quotient (u := u) (v := v) Φ.smooth'
    hder (SCV.continuous_schwartzPartialEval₁ Ψ).continuousAt
  have he : u =ᶠ[𝓝 0] fun s => F (t + s) := by
    filter_upwards [b.eventuallyEq_one] with s (hb : b s = 1)
    ext y
    change b s * F (t + s) y = F (t + s) y
    rw [hb, one_mul]
  have hv : v 0 = D := by
    ext y
    have h : HasDerivAt (fun s => F s y) (D y) (t + 0) := by simpa using hd y
    exact (hder 0 y).unique ((h.comp_const_add t 0).congr_of_eventuallyEq
      (he.mono fun s hs => congrArg (fun f : RealTest => f y) hs))
  have hz : u 0 = F t := by simpa only [add_zero] using he.eq_of_nhds
  rw [hv, hz] at hlim
  apply hlim.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he] with s h
  rw [h]

/-- At every time in the local group interval the transported test
differentiates to its Ward variation in the Schwartz topology. -/
theorem act_quotient {v : Fin 3 → RealTest} (B : Deformation.Variation.Motion v)
    (hv : IsCompactFamily v) (Δ : ℝ) {t : ℝ} (ht : |t| < B.r) (f : RealTest)
    (hf : HasCompactSupport ⇑f) :
    Tendsto (fun s : ℝ => s⁻¹ • (B.act Δ (t + s) f hf - B.act Δ t f hf))
      (𝓝[≠] 0) (𝓝 (wardTest Δ v (B.act Δ t f hf))) := by
  obtain ⟨K, hK, hc⟩ := B.act_support hv Δ f hf
  exact test_quotient (F := fun s => B.act Δ s f hf) (B.act_smooth Δ f hf)
    hK hc (B.act_deriv Δ ht f hf)

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
