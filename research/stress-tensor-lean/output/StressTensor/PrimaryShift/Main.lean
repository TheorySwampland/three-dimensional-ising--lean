module

public import StressTensor.PrimaryShift.Connected
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Conformal.Radial.Strong

/-! The unit magnetic pair differs from its disconnected value by
O(r^(2Δ)), uniformly over directions. Since the strict magnetic lower
bound gives 2Δ > 1, division by r leaves a vanishing error. -/

@[expose] public section
noncomputable section
namespace StressTensor.PrimaryShift

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Contact
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ r : ℝ} {K : MixedKernel} {k m : ℕ}
    {x : Config 2 k} {y : Config 2 m} {e : Point 2}

theorem antipodal_fits (he : radius e = 1) (hr : 0 < r) :
    Fits (r • e) (-(r • e)) (‖r • e‖/2) := by
  have he' : e ≠ 0 := by rintro rfl; simp [radius] at he
  have hp : 0 < ‖r • e‖ := norm_pos_iff.mpr (smul_ne_zero hr.ne' he')
  refine ⟨half_pos hp, by linarith, by rw [norm_neg]; linarith, ?_⟩
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul (2 : ℝ) (r • e), Real.norm_of_nonneg zero_le_two]
  linarith

theorem antipodal_length (he : radius e = 1) (hr : 0 < r) :
    radius (-(r • e) - r • e) = 2*r := by
  rw [← neg_add', ← two_smul ℝ]
  have hneg (u : Point 2) : radius (-u) = radius u := by simp [radius]
  rw [hneg, UniqueCFT.Radial.radius_scale two_pos, UniqueCFT.Radial.radius_scale hr, he, mul_one]

/-- All stress and magnetic positions, including their individual
polarizations, are held fixed. The radius threshold and constant in the
bound may be chosen before the direction of the colliding pair. -/
theorem centered_bound (h : IsMagneticCFTLimit ν z μ W Δ) (hl : HasSeparatedLimit ν z ℓ K)
    (hb : PredictionBound ν ℓ) (hs : IsSeparated (Fin.cons (0:Point 2) x) y)
    (A : Fin k → Tensor) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ e : Point 2, radius e = 1 →
      |Primary.centered Δ K x y A e r| ≤ C * r^(2*Δ) := by
  obtain ⟨ρ,ho⟩ := outside_exists hs
  obtain ⟨b,B,_,hB,hest⟩ := connected_bound h hl hb ho A
  have ht : Tendsto (fun r : ℝ => (b:ℝ)*(r/2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).div_const 2).const_mul (b : ℝ)
  refine ⟨(2:ℝ)^(2*Δ) * B, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const ho.positive] with r hr hρ e he
  change 0 < r at hr
  have hu : ‖r • e‖ ≤ r := by
    simpa only [UniqueCFT.Radial.radius_scale hr, he, mul_one] using
      UniqueCFT.norm_le_euclidean_radius (r • e)
  have hsmall := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu zero_le_two) (Nat.cast_nonneg b)) hρ
  have hc := hest _ _ _ (antipodal_fits he hr) hsmall
  rw [antipodal_length he hr, neg_mul, Real.rpow_neg (by positivity : 0 ≤ 2*r)] at hc
  have hp : 0 < (2*r)^(2*Δ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hc hp.le
  nth_rw 1 [← abs_of_pos hp] at hmul
  rw [← abs_mul, mul_sub, mul_inv_cancel_left₀ hp.ne'] at hmul
  rw [← mul_right_comm ((2 : ℝ)^(2*Δ)), ← Real.mul_rpow zero_le_two hr.le]
  exact hmul

theorem small (h : IsMagneticCFTLimit ν z μ W Δ) (hl : HasSeparatedLimit ν z ℓ K)
    (hb : PredictionBound ν ℓ) : Primary.Small Δ K := by
  intro k m x y hs A e he
  obtain ⟨C,_,hc⟩ := centered_bound h hl hb hs A
  have hd := (dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).1
  have hp : 0 < 2*Δ-1 := by linarith
  have ht := ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
    from nhdsWithin_le_nhds).rpow_const (p := 2*Δ-1) (Or.inr hp.le)).const_mul C
  rw [Real.zero_rpow hp.ne', mul_zero] at ht
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht)
  filter_upwards [self_mem_nhdsWithin, hc] with r hr hb'
  change 0 < r at hr
  rw [Function.comp_apply, abs_div, abs_of_pos hr, Real.rpow_sub hr, Real.rpow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hb' e he) hr.le

end StressTensor.PrimaryShift
end
