module

public import UniqueCFT.Lattice.Report.Response.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local signed functional is calibrated by the response to a single
spin. Positivity of one small cube of a test window gives a lower bound
uniform over all calibrations, including on a larger reporting cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

abbrev Functional := (SpinConfiguration → ℝ) →ₗ[ℝ] ℝ

structure Calibrated (ν : CriticalState) (r a K : ℝ) (L : Functional) : Prop where
  spin : ∀ i ∈ Annulus.core r a, L (fun σ => spinValue σ i) = gain ν a
  bound : ∀ F, Mixing.SpinLocal (Annulus.core r a) F →
    |L F| ≤ K * ∫ σ, |F σ| ∂ν.val.toMeasure

variable {ν : CriticalState} {p : NormalizationTest} {r R a K : ℝ} {f : RealTest} {L : Functional}

theorem Calibrated.restrict (h : Calibrated ν R a K L) (ha : 0 < a) (hr : r ≤ R) :
    Calibrated ν r a K L where
  spin i hi := h.spin i (Annulus.core_mono ha hr hi)
  bound F hF := h.bound F (hF.mono (Annulus.core_mono ha hr))

theorem Calibrated.window (h : Calibrated ν r a K L) (p : NormalizationTest)
    (hr : 0 < r) (ha : 0 < a) (hf : IsUnitBumpAt f 0 r) :
    L (fun σ => normalizedMagnetization ν p a σ f) =
      (∑ x ∈ Annulus.core r a, a^3 * f (latticePoint a x)) * gain ν a / normalization ν p a := by
  rw [window_sum ν p hr ha hf, map_smul, map_sum, smul_eq_mul, div_eq_inv_mul, Finset.sum_mul]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [map_smul, smul_eq_mul, h.spin i hi]

private theorem positive_cube (hf : IsUnitBumpAt f 0 r) :
    ∃ (x : Point 2) (d c : ℝ), 0 < d ∧ 0 < c ∧ ∀ y, dist y x ≤ d → c ≤ f y := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    have he := hf.mass
    simp [h] at he
  obtain ⟨c,hc,hcx⟩ := exists_between ((hf.nonneg x).lt_of_ne hx.symm)
  obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp ((f.continuous.tendsto x).eventually_const_lt hcx)
  exact ⟨x,d/2,c,half_pos hd,hc,fun y hy => (hb (hy.trans_lt (half_lt_self hd))).le⟩

theorem window_mass (hr : 0 < r) (hf : IsUnitBumpAt f 0 r) :
    ∃ b > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      b ≤ ∑ i ∈ Annulus.core r a, a^3 * f (latticePoint a i) := by
  obtain ⟨x,d,c,hd,hc,hw⟩ := positive_cube hf
  refine ⟨d^3 / 2 * c, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (Sharp.tendsto_cube_count_right hd x).eventually_const_le
    (half_lt_self (pow_pos hd _))] with a ha ht
  change 0 < a at ha
  let S := Sharp.cubeSites a d x
  have hs (i) (hi : i ∈ S) := hw _ (Sharp.cube_close ha hd hi)
  have hsub : S ⊆ Annulus.core r a := by
    intro i hi
    by_contra hn
    exact (hc.trans_le (hs i hi)).ne' (outside_core hr ha hf i hn)
  calc
    d^3 / 2 * c ≤ (a^3 * S.card) * c := mul_le_mul_of_nonneg_right ht hc.le
    _ = ∑ _i ∈ S, a^3 * c := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ S, a^3 * f (latticePoint a i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      mul_nonneg (by positivity) (hf.nonneg _)

theorem positive_window (ν : CriticalState) (p : NormalizationTest) (hr : 0 < r)
    (hf : IsUnitBumpAt f 0 r) :
    ∃ b > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ K L, Calibrated ν r a K L →
      b ≤ L (fun σ => normalizedMagnetization ν p a σ f) := by
  obtain ⟨c,hc,hm⟩ := window_mass hr hf
  obtain ⟨C,hC,hn⟩ := normalization_bounds ν p
  refine ⟨c/C, div_pos hc hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hm, hn] with a ha hm hn K L h
  change 0 < a at ha
  rw [h.window p hr ha hf, le_div_iff₀ hn.1]
  calc
    c / C * normalization ν p a ≤ c / C * (C * gain ν a) :=
      mul_le_mul_of_nonneg_left hn.2 (div_pos hc hC).le
    _ = c * gain ν a := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (gain_pos ν a).le

end UniqueCFT.Report.Response
end
