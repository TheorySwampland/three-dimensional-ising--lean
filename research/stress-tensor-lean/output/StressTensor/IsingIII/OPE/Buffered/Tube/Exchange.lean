module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Point
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import OSReconstruction.SCV.SchwartzComplete

/-! Integrating compactly supported families of Schwartz functions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open MeasureTheory Set
open scoped ENNReal

/-- A continuous family on a compact set has a weak integral in a complete
locally convex space. Finite families of functionals are handled by taking
an ordinary vector average in the image of the compact closed convex hull. -/
private theorem compact_weak_integral
    {E X : Type*} [TopologicalSpace E] [T2Space E] [MeasureSpace E]
    [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X] [CompleteSpace X]
    [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {K : Set E} (hK : IsCompact K) {u : E → X} (hu : ContinuousOn u K) :
    ∃ Φ : X, ∀ L : X →L[ℝ] ℂ, L Φ = ∫ x in K, L (u x) := by
  classical
  by_cases h0 : volume K = 0
  · exact ⟨0, fun L => (map_zero L).trans (setIntegral_measure_zero _ h0).symm⟩
  let C := closure (convexHull ℝ (u '' K))
  have hc : IsCompact C :=
    (hK.image_of_continuousOn hu).totallyBounded.convexHull.closure.isCompact_of_isClosed
      isClosed_closure
  have hv : Convex ℝ C := (convex_convexHull ℝ (u '' K)).closure
  let D : (X →L[ℝ] ℂ) → Set X := fun L =>
    {y | L (volume.real K • y) = ∫ x in K, L (u x)}
  have hd : ∀ L, IsClosed (D L) := fun L =>
    isClosed_eq (L.continuous.comp (continuous_const.smul continuous_id)) continuous_const
  have hfinite : ∀ I : Finset (X →L[ℝ] ℂ), (C ∩ ⋂ L ∈ I, D L).Nonempty := by
    intro I
    let q : X →L[ℝ] (↥I → ℂ) := ContinuousLinearMap.pi fun i : ↥I => i.val
    have hq : Convex ℝ (q '' C) := hv.linear_image q.toLinearMap
    have hi : IntegrableOn (fun x => q (u x)) K :=
      (q.continuous.comp_continuousOn hu).integrableOn_compact hK
    have hm : ∀ᵐ x ∂volume.restrict K, q (u x) ∈ q '' C := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact mem_image_of_mem q (subset_closure (subset_convexHull ℝ _ (mem_image_of_mem u hx)))
    obtain ⟨y, hy, hey⟩ := hq.set_average_mem (hc.image q.continuous).isClosed
      h0 hK.measure_ne_top hm hi
    have heq : q (volume.real K • y) = ∫ x in K, q (u x) := by
      rw [map_smul, hey, setAverage_eq, smul_inv_smul₀]
      exact (ENNReal.toReal_pos h0 hK.measure_ne_top).ne'
    refine ⟨y, hy, mem_iInter₂.mpr fun L hL => ?_⟩
    let i : ↥I := ⟨L, hL⟩
    exact (congrFun heq i).trans (eval_integral (f := fun x => q (u x))
      (μ := volume.restrict K) (integrable_pi_iff.mp hi) i)
  obtain ⟨y, _, hy⟩ := hc.inter_iInter_nonempty D hd hfinite
  exact ⟨volume.real K • y, fun L => mem_iInter.mp hy L⟩

/-- A compactly supported parameter integral commutes with every tempered
distribution. The parameter and frequency spaces can have different dimensions. -/
theorem compact_exchange {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    (T : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ] ℂ)
    (f : SchwartzMap E ℂ) (hf : HasCompactSupport (⇑f))
    (g : E → SchwartzMap (Fin m → ℝ) ℂ)
    (hg : ∀ x ∈ tsupport (⇑f), ContinuousAt g x) :
    ∃ Φ : SchwartzMap (Fin m → ℝ) ℂ,
      (∀ ξ, Φ ξ = ∫ x, g x ξ * f x) ∧ T Φ = ∫ x, T (g x) * f x := by
  have hu : ContinuousOn (fun x => f x • g x) (tsupport (⇑f)) :=
    fun x hx => (f.continuous.continuousAt.smul (hg x hx)).continuousWithinAt
  obtain ⟨Φ, hΦ⟩ := compact_weak_integral hf hu
  have he : ∀ L : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ] ℂ, L Φ = ∫ x, L (g x) * f x := by
    intro L
    calc
      L Φ = ∫ x in tsupport (⇑f), L (f x • g x) := hΦ (L.restrictScalars ℝ)
      _ = ∫ x, L (f x • g x) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, map_zero]
      _ = ∫ x, L (g x) * f x := by
        apply integral_congr_ae
        filter_upwards with x
        rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨Φ, fun ξ => ?_, he T⟩
  exact he ((BoundedContinuousFunction.evalCLM ℂ ξ).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Fin m → ℝ) ℂ))

#check @compact_weak_integral
#print axioms compact_weak_integral
#check @compact_exchange
#print axioms compact_exchange

end StressTensor.IsingIII.OPE.Buffered.Tube
end
