module

public import StressTensor.Lower.Derivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integration by parts on the joint configuration space. Only the
separated magnetic two-point kernel occurs in the argument. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {μ : FieldLaw} {Δ b R : ℝ} {K : CorrelationKernel}
    {f g : RealTest} {v : Fin 3 → RealTest}

namespace Pair

variable (h : Pair R f g)
include h

theorem derivative_weighted (hk : PairPower K Δ b) :
    let G := fun p : Position => fderiv ℝ (K 2) p tangent * wardProduct ![f, g] p
    Continuous G ∧ HasCompactSupport G := by
  refine ⟨?_, (hasCompactSupport_wardProduct h.compact).mul_left⟩
  refine continuous_of_tsupport fun p hp => ?_
  have hw : p ∈ tsupport (wardProduct ![f, g]) := by
    refine closure_minimal ?_ (isClosed_tsupport _) hp
    intro x hx
    exact subset_tsupport _ (right_ne_zero_of_mul hx)
  have hs := hk.smooth (h.ordered_product p hw)
  exact ((hs.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).mul
    (contDiff_wardProduct _).continuous.continuousAt

theorem derivative_pos (hk : PairPower K Δ b) (hd : 0 < Δ) (hb : 0 < b) :
    0 < ∫ p : Position, fderiv ℝ (K 2) p tangent * wardProduct ![f, g] p := by
  let G := fun p : Position => fderiv ℝ (K 2) p tangent * wardProduct ![f, g] p
  obtain ⟨hc, hs⟩ := h.derivative_weighted hk
  have hnn : 0 ≤ G := by
    intro p
    by_cases hp : p ∈ tsupport (wardProduct ![f, g])
    · refine mul_nonneg (hk.translation_pos hd hb (h.ordered_product p hp)).le ?_
      simp only [wardProduct, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact mul_nonneg (h.left.nonneg _) (h.right.nonneg _)
    simp [G, image_eq_zero_of_notMem_tsupport hp]
  let q : Position := ![0, far R]
  have he : wardProduct ![f, g] q ≠ 0 := by
    simp only [q, wardProduct, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero h.left.center h.right.center
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hnn
    (mul_ne_zero (hk.translation_pos hd hb (h.ordered_product q (subset_tsupport _ he))).ne' he)

/-- Integration by parts transfers the variation from the first probe to
the smooth magnetic two-point kernel. No boundary at a collision is crossed. -/
theorem derivative_integral (hK : RepresentsSeparatedMoments μ K) (hk : PairPower K Δ b) :
    mixedMoment μ ![-partialTest 0 f, g] =
      ∫ p : Position, fderiv ℝ (K 2) p tangent * wardProduct ![f, g] p := by
  let : Measure.IsAddHaarMeasure (volume : Measure Position) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Point 2)))
  have hc := hasCompactSupport_wardProduct h.compact
  have hinj (p : Position) (hp : p ∈ tsupport (wardProduct ![f, g])) :=
    ordered_injective (h.ordered_product p hp)
  have he : wardProduct ![-partialTest 0 f, g] =
      fun p => -fderiv ℝ (wardProduct ![f, g]) p tangent := funext (product_shift f g)
  have hsub : tsupport (wardProduct ![-partialTest 0 f, g]) ⊆
      tsupport (wardProduct ![f, g]) := by
    rw [he]
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro p hp
    by_contra hh
    exact hp (by simp [fderiv_of_notMem_tsupport ℝ hh])
  have hc' : HasCompactSupport (wardProduct ![-partialTest 0 f, g]) :=
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hsub
  obtain ⟨hi, hm⟩ := integral_wardProduct hK hc' (fun p hp => hinj p (hsub hp))
  obtain ⟨ht, hs⟩ := h.derivative_weighted hk
  have hg : Integrable (fun p => K 2 p * fderiv ℝ (wardProduct ![f, g]) p tangent) volume := by
    simpa only [he, mul_neg, Pi.neg_def, neg_neg] using hi.neg
  have hw := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (ht.integrable_of_hasCompactSupport hs) hg (integral_wardProduct hK hc hinj).1
    (fun p hp => (hk.smooth (h.ordered_product p hp)).differentiableAt (by simp))
    (fun p _ => (contDiff_wardProduct _).differentiable (by simp) p)
  rw [← hm, he]
  simp only [mul_neg, integral_neg, hw, neg_neg]

/-- Nonzero Ward measurement for a divergence-free velocity at any positive
scale. Its proof uses only the two magnetic slots. -/
theorem response_pos (hK : RepresentsSeparatedMoments μ K) (hk : PairPower K Δ b)
    (hd : 0 < Δ) (hb : 0 < b) (hv : Velocity R v) (w : ℝ) :
    0 < Ward.response μ w v ![f, g] := by
  rw [h.response hv, h.derivative_integral hK hk]
  exact h.derivative_pos hk hd hb

theorem translation_pos {S : Ward.Reading} (ht : Ward.IsTranslation μ S)
    (hK : RepresentsSeparatedMoments μ K) (hk : PairPower K Δ b)
    (hd : 0 < Δ) (hb : 0 < b) (hv : Velocity R v) :
    0 < S 2 (strain v) ![f, g] := by
  rw [ht 2 _ h.compact v hv.compact]
  exact h.response_pos hK hk hd hb hv 0

end Pair
end StressTensor.Lower
end
