module

public import UniqueCFT.Lattice.TwoPoint.Power
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Bounds on the dimension of a scale-covariant tangent. These use
the actual spin estimates and need neither full convergence of the laws
nor a hypothesis of regular variation with nonzero amplitude. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.TwoPoint

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ}

private theorem nonpos_of_bounded_power {b C : ℝ} (h : ∀ t : ℝ, 1 ≤ t → t ^ b ≤ C) :
    b ≤ 0 := by
  by_contra! hb
  obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop hb).eventually (eventually_gt_atTop C))).exists
  exact hlt.not_ge (h t ht)

/-- The axial infrared estimate bounds the dimension from below by the
free scalar value. -/
theorem dimension_ge_half (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    1 / 2 ≤ Δ := by
  obtain ⟨E, _, hE⟩ := radial_sliding ν
  have hb : 1 + -2 * Δ ≤ 0 := by
    apply nonpos_of_bounded_power (C := E)
    intro t ht
    have ht' := zero_lt_one.trans_le ht
    have h := hE hμ hK 1 t zero_lt_one ht
    rw [radial_power hμ hs hK ht', ← mul_assoc, one_mul] at h
    rw [Real.rpow_add ht', Real.rpow_one]
    exact le_of_mul_le_mul_right h (radial_pos hμ hK zero_lt_one)
  linarith

/-- The square bubble yields one strict upper bound shared by all
scale-covariant tangents of the specified critical state. -/
theorem uniform_dimension_upper (ν : CriticalState) :
    ∃ γ : ℝ, 1 / 2 < γ ∧ γ < 3 / 4 ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ},
        IsSubsequentialScalingLimit ν p a μ → IsScaleCovariant μ Δ →
        RepresentsSeparatedMoments μ K → Δ ≤ γ := by
  obtain ⟨β, C, hβ, hβ', _, hb⟩ := radial_power_lower ν
  refine ⟨β / 2, by linarith, by linarith, ?_⟩
  intro p a μ K Δ hμ hs hK
  have he : -β - -2 * Δ ≤ 0 := by
    apply nonpos_of_bounded_power (C := C)
    intro t ht
    have ht' := zero_lt_one.trans_le ht
    have h := hb hμ hK 1 t zero_lt_one ht
    rw [radial_power hμ hs hK ht', ← mul_assoc, one_div, Real.inv_rpow ht'.le] at h
    rw [Real.rpow_sub ht', Real.rpow_neg ht'.le, div_le_iff₀ (Real.rpow_pos_of_pos ht' _)]
    exact le_of_mul_le_mul_right h (radial_pos hμ hK zero_lt_one)
  linarith

/-- The dimension range follows for one specified scale-covariant weak limit. -/
theorem dimension_bounds (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    1 / 2 ≤ Δ ∧ Δ < 3 / 4 := by
  obtain ⟨_, _, hu, hb⟩ := uniform_dimension_upper ν
  exact ⟨dimension_ge_half hμ hs hK, (hb hμ hs hK).trans_lt hu⟩

/-- For this one tangent it suffices to exclude the Coulomb two-point
profile. No uniform estimate on the other tangents is needed. -/
theorem dimension_gt_half_of_not_coulomb (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hne : ¬ ∀ t : ℝ, 0 < t → radial K t = radial K 1 / t) : 1 / 2 < Δ := by
  refine (dimension_ge_half hμ hs hK).lt_of_ne ?_
  intro hd
  apply hne
  intro t ht
  rw [radial_power hμ hs hK ht, ← hd, show (-2 : ℝ) * (1 / 2) = -1 by norm_num,
    Real.rpow_neg ht.le, Real.rpow_one, div_eq_mul_inv, mul_comm]

/-- A strict two-point drop at a single doubling rules out the free dimension. -/
theorem dimension_gt_half_of_drop (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K)
    (hdrop : 2 * radial K 2 < radial K 1) : 1 / 2 < Δ := by
  apply dimension_gt_half_of_not_coulomb hμ hs hK
  intro h
  rw [h 2 (by norm_num)] at hdrop
  linarith

end UniqueCFT.TwoPoint
end

