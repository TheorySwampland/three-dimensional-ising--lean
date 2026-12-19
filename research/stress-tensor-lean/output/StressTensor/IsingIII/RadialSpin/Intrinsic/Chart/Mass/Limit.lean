module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity
public import StressTensor.Joint.Probe.Basic

/-! The conformal weight is continuous on shrinking magnetic windows
away from the pole of the ball chart. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.DoubleCone
open scoped Topology

theorem k_weight_limit (Δ : ℝ) {x : Point 2} {f : ℕ → RealTest}
    (hx : x ≠ ex) (hf : Joint.Pinches x f) :
    Tendsto (fun n => ∫ y, euclideanScale y ^ Δ * f n y)
      atTop (𝓝 (euclideanScale x ^ Δ)) := by
  let w := fun y => euclideanScale y ^ Δ
  have hd : Continuous euclideanDenom := by
    unfold euclideanDenom
    simp only [euclidean_square]
    fun_prop
  have hc : ContinuousAt euclideanScale x :=
    continuousAt_const.div hd.continuousAt (euclideanDenom_pos hx).ne'
  have hw : ContinuousAt w x := hc.rpow_const (.inl (euclideanScale_pos hx).ne')
  have hm : Measurable w := (measurable_const.div hd.measurable).pow_const Δ
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Metric.tendsto_nhds.mp hw (ε / 2) (half_pos hε))
  filter_upwards [hf δ hδ] with n hn
  have hi : Integrable (f n) volume :=
    (f n).continuous.integrable_of_hasCompactSupport hn.hasCompactSupport
  let err := fun y => (w y - w x) * f n y
  have hbound : ∀ᵐ y ∂volume, ‖err y‖ ≤ ε / 2 * f n y := by
    refine Eventually.of_forall fun y => ?_
    by_cases hy : f n y = 0
    · simp [err, hy]
    have hxy : dist (w y) (w x) < ε / 2 := hb (hn.support hy)
    rw [Real.dist_eq] at hxy
    change ‖(w y - w x) * f n y‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn.nonneg _)]
    exact mul_le_mul_of_nonneg_right hxy.le (hn.nonneg _)
  have herr : Integrable err volume := (hi.const_mul (ε / 2)).mono'
    ((hm.sub measurable_const).mul (f n).continuous.measurable).aestronglyMeasurable hbound
  have he : (∫ y, w y * f n y) = (∫ y, err y) + w x := by
    have heq (y) : w y * f n y = err y + w x * f n y := by
      simp only [err, sub_mul, sub_add_cancel]
    simp_rw [heq]
    rw [integral_add herr (hi.const_mul _), integral_const_mul, hn.mass, mul_one]
  change dist (∫ y, w y * f n y) (w x) < ε
  rw [he, dist_eq_norm, add_sub_cancel_right]
  refine (norm_integral_le_of_norm_le (hi.const_mul _) hbound).trans_lt ?_
  rw [integral_const_mul, hn.mass, mul_one]
  exact half_lt_self hε

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
