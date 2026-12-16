module

public import UniqueCFT.Lattice.Report.Annulus
public import UniqueCFT.Lattice.Sharp.WindowScale
public import UniqueCFT.Lattice.PlaneTrace.Scale
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Physical estimates for a compact magnetic window. All bounds hold on
the full filter of positive meshes, independently of a choice of tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rawMagnetization_apply_eq_tsum axialCorrelation IsUnitBumpAt)
open scoped Topology

variable (ν : CriticalState) (p : NormalizationTest) {r a : ℝ} {f : RealTest}

def gain (ν : CriticalState) (a : ℝ) : ℝ := Real.sqrt (axialCorrelation ν ⌊1/a⌋₊)

theorem gain_pos (a : ℝ) : 0 < gain ν a := Real.sqrt_pos.mpr (Overlap.axial_pos ν _)

theorem gain_sq (a : ℝ) : gain ν a ^ 2 = axialCorrelation ν ⌊1/a⌋₊ :=
  Real.sq_sqrt (Overlap.axial_pos ν _).le

theorem normalization_bounds :
    ∃ C > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < normalization ν p a ∧
      normalization ν p a ≤ C * gain ν a := by
  obtain ⟨C,hC,hc⟩ := PlaneTrace.normalization_upper ν p
  obtain ⟨D,hD,hd⟩ := Sharp.exists_axial_normalization ν p
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc,hd] with a hu hl
  have hp := gain_pos ν a
  rw [← gain_sq] at hl
  constructor
  · have hn : 0 ≤ normalization ν p a := Real.sqrt_nonneg _
    by_contra! h
    rw [le_antisymm h hn, zero_pow (by decide : 2 ≠ 0), mul_zero] at hl
    exact not_lt_of_ge hl (pow_pos hp _)
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hp.le)
    rw [mul_pow, Real.sq_sqrt hC.le, gain_sq, one_div]
    exact hu

theorem window_second (hf : IsUnitBumpAt f 0 r) :
    ∃ B > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ σ, (normalizedMagnetization ν p a σ f)^2 ∂ν.val.toMeasure) ≤ B := by
  let q : NormalizationTest := {
    test := f
    nonnegative := hf.nonneg
    nonzero := by
      intro he
      have h := hf.mass
      rw [he] at h
      simp at h }
  obtain ⟨C,hC,hc⟩ := PlaneTrace.normalization_upper ν q
  obtain ⟨D,hD,hd⟩ := Sharp.exists_axial_normalization ν p
  refine ⟨C*D, mul_pos hC hD, ?_⟩
  filter_upwards [hc,hd] with a hu hl
  rw [one_div] at hl
  have hb : normalization ν q a ^ 2 ≤ C * D * normalization ν p a ^ 2 :=
    (hu.trans (mul_le_mul_of_nonneg_left hl hC.le)).trans_eq (mul_assoc _ _ _).symm
  have hr : (∫ σ, (rawMagnetization a σ f)^2 ∂ν.val.toMeasure) = normalization ν q a ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  change (∫ σ, ((normalization ν p a)⁻¹ * rawMagnetization a σ f)^2 ∂ν.val.toMeasure) ≤ _
  simp only [mul_pow, integral_const_mul, hr, inv_pow]
  by_cases hn : normalization ν p a = 0
  · simp [hn, (mul_pos hC hD).le]
  rw [inv_mul_le_iff₀ (sq_pos_of_ne_zero hn), mul_comm]
  exact hb

theorem outside_core (hr : 0 < r) (ha : 0 < a) (hf : IsUnitBumpAt f 0 r)
    (x : Site) (hx : x ∉ Annulus.core r a) : f (latticePoint a x) = 0 := by
  by_contra he
  apply hx
  rw [Annulus.mem_core_iff ha hr]
  simpa only [Metric.mem_closedBall, dist_zero_right] using hf.support he

theorem window_sum (hr : 0 < r) (ha : 0 < a) (hf : IsUnitBumpAt f 0 r) :
    (fun σ => normalizedMagnetization ν p a σ f) =
      (normalization ν p a)⁻¹ • ∑ x ∈ Annulus.core r a,
        (a^3 * f (latticePoint a x)) • (fun σ => spinValue σ x) := by
  funext σ
  change (normalization ν p a)⁻¹ * rawMagnetization a σ f = _
  rw [show rawMagnetization a σ f = ∑' x, a ^ 3 * spinValue σ x * f (latticePoint a x) from
    rawMagnetization_apply_eq_tsum ha σ f, tsum_eq_sum (s := Annulus.core r a)]
  · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_right_comm (a^3)]
  · intro x hx
    rw [outside_core hr ha hf x hx, mul_zero]

theorem window_local (hr : 0 < r) (ha : 0 < a) (hf : IsUnitBumpAt f 0 r) :
    Mixing.SpinLocal (Annulus.core r a) (fun σ => normalizedMagnetization ν p a σ f) := by
  rw [window_sum ν p hr ha hf]
  intro σ τ h
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i hi => by simp only [spinValue, h i hi])

end UniqueCFT.Report.Response
end
