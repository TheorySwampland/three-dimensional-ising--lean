module

public import QFTModel.Ising3D.Definition
public import NonzeroQFT.SelectionInput
import NonzeroQFT.SelectionBlockSum
import NonzeroQFT.Magnetization
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! A direct variance bound for arbitrary positive real lattice spacings.
Tile the reciprocal grid, bound the sampled test by a common summable
envelope, and rescale the cell volume. -/

@[expose] public section
noncomputable section
namespace IsingI.Window

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (selectionProbe boxSusceptibility
  isMagnetizationAtMesh continuous_rawMagnetization tileIndex tileIndex_norm_le
  summable_one_add_latticePoint_norm_pow_inv)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (selectionProbe_variance memLp_normalizedMagnetization_and_lpNorm_le_of_tiling)

/-- Pull back a test by dilation, keeping the volume factor separate. -/
private def pull (r : ℝ) (hr : 0 < r) (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Point 2 ≃L[ℝ] Point 2) f

/-- One summable tile envelope works for every outward dilation.
The decay exponent four is strictly larger than the space dimension. -/
private theorem tile_bound (f : RealTest) :
    ∃ D : Site → ℝ, Summable D ∧ (∀ k, 0 ≤ D k) ∧
      ∀ R : ℕ, 0 < R → ∀ (r : ℝ) (hr : 0 < r), 1 ≤ r → ∀ x : Site,
        |pull r hr f (latticePoint (R : ℝ)⁻¹ x)| ≤ D (tileIndex R x) := by
  let q : Seminorm ℝ RealTest :=
    (Finset.Iic (4, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)
  let B := 8 ^ 4 * (2 ^ 4 * q f)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (mul_nonneg (by positivity) (apply_nonneg q f))
  let D (k : Site) := B / (1 + ‖latticePoint 1 k‖) ^ 4
  refine ⟨D, ?_, fun k => div_nonneg hB (by positivity), ?_⟩
  · simpa only [D, div_eq_mul_inv, inv_pow] using!
      summable_one_add_latticePoint_norm_pow_inv.mul_left B
  intro R hR r hr hle x
  let y := r • latticePoint (R : ℝ)⁻¹ x
  have hnorm : ‖latticePoint (R : ℝ)⁻¹ x‖ ≤ ‖y‖ := by
    rw [show y = r • latticePoint (R : ℝ)⁻¹ x from rfl, norm_smul, Real.norm_of_nonneg hr.le]
    exact le_mul_of_one_le_left (norm_nonneg _) hle
  have hindex : 1 + ‖latticePoint 1 (tileIndex R x)‖ ≤ 8 * (1 + ‖y‖) := by
    have h : ‖latticePoint 1 (tileIndex R x)‖ ≤ 8 * ‖latticePoint (R : ℝ)⁻¹ x‖ + 1 :=
      tileIndex_norm_le R hR x
    linarith only [h, hnorm]
  have hdec : (1 + ‖y‖)^4 * ‖f y‖ ≤ 2 ^ 4 * q f := by
    simpa [q] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4, 0)) (k := 4) (n := 0) le_rfl le_rfl f y
  change |f y| ≤ B / (1 + ‖latticePoint 1 (tileIndex R x)‖) ^ 4
  rw [← Real.norm_eq_abs, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖f y‖ * (8 * (1 + ‖y‖)) ^ 4 := by gcongr
    _ = 8 ^ 4 * ((1 + ‖y‖)^4 * ‖f y‖) := by ring
    _ ≤ B := mul_le_mul_of_nonneg_left hdec (by positivity)

/-- The unnormalized magnetization transforms exactly, including its
cell volume. This uses only convergence of the lattice sum at fixed mesh. -/
private theorem raw_pull {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (σ : SpinConfiguration) (f : RealTest) :
    rawMagnetization (r * b) σ f = r ^ 3 * rawMagnetization b σ (pull r hr f) := by
  have ha : IsMagnetizationAtMesh (r * b) := isMagnetizationAtMesh (mul_pos hr hb)
  have hb' : IsMagnetizationAtMesh b := isMagnetizationAtMesh hb
  refine (hasSum_apply (ha.1 σ) f).unique
    (((hasSum_apply (hb'.1 σ) (pull r hr f)).mul_left (r ^ 3)).congr_fun ?_)
  intro x
  change ((r * b) ^ 3 * spinValue σ x) * f (latticePoint (r * b) x) =
    r ^ 3 * ((b ^ 3 * spinValue σ x) * f (r • latticePoint b x))
  have h : latticePoint (r * b) x = r • latticePoint b x := by
    ext i
    simp only [latticePoint, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h, mul_pow]
  ring

private theorem normalization_lpNorm (ν : CriticalState) (p : NormalizationTest)
    {a : ℝ} (ha : 0 < a) :
    normalization ν p a = lpNorm (fun σ => rawMagnetization a σ p.test) 2 ν.val.toMeasure := by
  have hc : Continuous (fun σ => rawMagnetization a σ p.test) :=
    (continuous_eval_const _).comp (continuous_rawMagnetization ha)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hc.measurable.aestronglyMeasurable, normalization, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

/-- The same constant works throughout each range 1 ≤ aR ≤ 2, without a
subsequence and without any infrared or bubble hypothesis. -/
theorem variance_upper_comparable (ν : CriticalState) (p : NormalizationTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (R : ℕ), 0 < a → 0 < R →
      1 ≤ a * (R : ℝ) → a * (R : ℝ) ≤ 2 →
      normalization ν p a ^ 2 ≤ C * (boxSusceptibility ν R / (R : ℝ)^3) := by
  obtain ⟨D, hD, hD0, hw⟩ := tile_bound p.test
  let d := (∑' k, D k) + 1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (tsum_nonneg hD0) one_pos
  refine ⟨(8 * d)^2 * 27, by positivity, ?_⟩
  intro a R ha hR hlo hhi
  let r := a * (R : ℝ)
  let b := (R : ℝ)⁻¹
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hr : 0 < r := mul_pos ha hR'
  have hb : 0 < b := inv_pos.mpr hR'
  have he : r * b = a := mul_inv_cancel_right₀ hR'.ne' _
  let hm := isMagnetizationAtMesh hb
  let z := ConstructiveQFT.Model.Ising3D.ScalingLimit.normalization ν selectionProbe b
  let F := fun σ => ConstructiveQFT.Model.Ising3D.ScalingLimit.normalizedMagnetization
    ν selectionProbe b σ (pull r hr p.test)
  have hz : 0 < z := (selectionProbe_variance ν R hR hm).1
  have hF : lpNorm F 2 ν.val.toMeasure ≤ d :=
    (memLp_normalizedMagnetization_and_lpNorm_le_of_tiling ν R hR hm (pull r hr p.test)
      D hD hD0 (hw R hR r hr hlo)).2.trans (le_add_of_nonneg_right zero_le_one)
  have heq : (fun σ => rawMagnetization a σ p.test) = (r ^ 3 * z) • F := by
    funext σ
    change rawMagnetization a σ p.test =
      r ^ 3 * z * (z⁻¹ * rawMagnetization b σ (pull r hr p.test))
    rw [mul_assoc, mul_inv_cancel_left₀ hz.ne', ← raw_pull hb hr, he]
  have hnorm : normalization ν p a ≤ (8 * d) * z := by
    rw [normalization_lpNorm ν p ha, heq, lpNorm_const_smul, coe_nnNorm,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) hz.le)]
    have hr3 : r ^ 3 ≤ 8 := (pow_le_pow_left₀ hr.le hhi 3).trans_eq (by norm_num)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hr3 hz.le) hF lpNorm_nonneg
      (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ((8 * d) * z)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm _
    _ = (8 * d)^2 * z^2 := mul_pow _ _ _
    _ ≤ (8 * d)^2 * (27 * ((R : ℝ)⁻¹)^3 * boxSusceptibility ν R) :=
      mul_le_mul_of_nonneg_left (selectionProbe_variance ν R hR hm).2 (sq_nonneg _)
    _ = _ := by rw [inv_pow, div_eq_mul_inv]; ring

/-- At every sufficiently small positive mesh, the variance is controlled
by susceptibility per unit volume at the rounded reciprocal radius. -/
theorem variance_upper (ν : CriticalState) (p : NormalizationTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      normalization ν p a ^ 2 ≤ C * (boxSusceptibility ν ⌈a⁻¹⌉₊ / (⌈a⁻¹⌉₊ : ℝ)^3) := by
  obtain ⟨C, hC, h⟩ := variance_upper_comparable ν p
  refine ⟨C, hC, ?_⟩
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hpos, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with a ha ha'
  apply h a _ ha (Nat.ceil_pos.mpr (inv_pos.mpr ha))
  · exact (mul_inv_cancel₀ ha.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha.le)
  · have hu := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (inv_pos.mpr ha).le) ha
    rw [mul_add, mul_inv_cancel₀ ha.ne', mul_one] at hu
    linarith only [hu, ha']

end IsingI.Window
end
