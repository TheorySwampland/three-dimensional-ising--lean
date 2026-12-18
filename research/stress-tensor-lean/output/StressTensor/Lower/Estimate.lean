module

public import StressTensor.Lower.Scale
public import StressTensor.Lower.Detection

/-! Size of the separated response in terms of the exterior L² prediction
of one shear. The proof uses ordinary Cauchy–Schwarz and the degree-four
magnetic moment; a Wick estimate is unnecessary in a scale-covariant law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open MeasureTheory QFTInfra.Foundation UniqueCFT.Coupling UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest}
    {B : Insertion μ} {w : ℝ → Ambient μ}

theorem cost_integrable (hv : IsCompactFamily v) :
    Integrable (fun x => cost (strain v x)) volume := by
  have hs := Ward.strain_test hv
  have hc : Continuous (fun x => cost (strain v x)) := by
    refine continuous_finsetSum _ fun i _ => ?_
    apply Continuous.abs
    apply Continuous.mul _ continuous_const
    fin_cases i
    · exact (hs.2.2 0 1).continuous
    · exact (hs.2.2 0 2).continuous
    · exact (hs.2.2 1 2).continuous
    · exact (hs.2.2 0 0).continuous
    · exact (hs.2.2 1 1).continuous
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hs.1 ?_)
  intro x hx
  by_contra hn
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport hn, cost_zero])

theorem pairing_bound (hμ : IsSubsequentialScalingLimit ν p a μ) (hm : Magnetic μ Δ)
    (hl : Linear B) (ho : ShearOrbit B w) (hp : Pair R f g) (hv : Velocity R v)
    (x : Point 2) :
    ‖pairing (B x (R / 2) (strain v x)) f g‖ ≤
      cost (strain v x) * (‖Shear.predict R (w R)‖ * ‖hm.vector f g‖) := by
  by_cases hx : x ∈ tsupport (strain v)
  · rw [pairing_expansion hm hl ho hp hv hx, cost, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have he := hp.pulled hv (motion x i) hx
    have hh : outside (2 * R) ⊆ outside R :=
      fun _ hh => lt_trans (by linarith only [hp.positive] : R < 2 * R) hh
    have hmem := hm.vector_local he.compact_f he.compact_g
      (he.outside_f.trans hh) (he.outside_g.trans hh)
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold pairing
    rw [← hm.vector_pair, ← Shear.predict_inner _ hmem]
    exact (norm_inner_le_norm _ _).trans_eq
      (congrArg (‖Shear.predict R (w R)‖ * ·) (hm.vector_pull hμ (motion x i) f g))
  rw [pairing_vanishes hl hp.positive hx, image_eq_zero_of_notMem_tsupport hx,
    cost_zero, zero_mul, norm_zero]

theorem response_bound (hμ : IsSubsequentialScalingLimit ν p a μ) (hm : Magnetic μ Δ)
    (hl : Linear B) (ho : ShearOrbit B w) (hr : Reads B) (hp : Pair R f g) (hv : Velocity R v) :
    Ward.response μ 0 v ![f,g] ≤
      totalCost v * (‖Shear.predict R (w R)‖ * ‖hm.vector f g‖) := by
  have hh := norm_integral_le_of_norm_le
    ((cost_integrable hv.compact).mul_const (‖Shear.predict R (w R)‖ * ‖hm.vector f g‖))
    (Filter.Eventually.of_forall (pairing_bound hμ hm hl ho hp hv))
  rw [integral_mul_const, ← hr hp hv, Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

/-- Uniform lower bound from a single pair of fixed probability bumps.
Only the field law is rescaled. No covariance of the stress under dilations
and no singular-value bound are used. -/
theorem lower_prediction (hμ : IsSubsequentialScalingLimit ν p a μ) (hm : Magnetic μ Δ)
    (hl : Linear B) (ho : ShearOrbit B w) (hr : Reads B) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → c ≤ R ^ 3 * ‖Shear.predict R (w R)‖ := by
  obtain ⟨f, g, hp, _⟩ := exists_pair one_pos
  obtain ⟨v, hv⟩ := exists_velocity one_pos
  let M := totalCost v * ‖hm.vector f g‖
  have hresp := hm.response_pos hp hv 0
  have hM : 0 < M := by
    have h := hresp.trans_le (response_bound hμ hm hl ho hr hp hv)
    rw [mul_left_comm] at h
    exact pos_of_mul_pos_right h (norm_nonneg _)
  refine ⟨Ward.response μ 0 v ![f,g] / M, div_pos hresp hM, fun R hR => ?_⟩
  have hu := response_bound hμ hm hl ho hr (hp.rescale hR) (hv.rescale hR)
  rw [response_rescale hm hR hp hv, totalCost_rescale, vector_rescale] at hu
  have he := mul_le_mul_of_nonneg_left hu hR.le
  rw [mul_inv_cancel_left₀ hR.ne'] at he
  rw [div_le_iff₀ hM]
  apply le_of_mul_le_mul_left _ (factor_pos Δ hR)
  exact he.trans_eq (by unfold M; ring)

/-- The unprojected reading obeys the same lower bound. -/
theorem lower_norm (hμ : IsSubsequentialScalingLimit ν p a μ) (hm : Magnetic μ Δ)
    (hl : Linear B) (ho : ShearOrbit B w) (hr : Reads B) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → c ≤ R ^ 3 * ‖w R‖ := by
  obtain ⟨c, hc, hb⟩ := lower_prediction hμ hm hl ho hr
  exact ⟨c, hc, fun R hR => (hb R hR).trans
    (mul_le_mul_of_nonneg_left (Shear.predict_norm_le R _) (pow_nonneg hR.le _))⟩

end StressTensor.Lower
end
