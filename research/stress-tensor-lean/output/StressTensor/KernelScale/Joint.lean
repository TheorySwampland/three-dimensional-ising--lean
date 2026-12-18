module

public import UniqueCFT.Lattice.Transfer.Cylinder
public import UniqueCFT.Lattice.Mirror.Translate
import UniqueCFT.Lattice.Report.Lift.Test
import NonzeroQFT.Magnetization
import Mathlib.Tactic.Ring

/-! Translation of a finite cylinder along any convergent sequence
of physical lattice offsets. Uniform convergence on bounded sets of
Schwartz tests provides the required joint continuity. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.Mixing UniqueCFT.Transfer
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {z : Point 2} {k : ℕ}

/-- Exact lattice translation at any positive real spacing. -/
theorem shifted_field (ν : CriticalState) (p : NormalizationTest)
    {b : ℝ} (hb : 0 < b) (σ : SpinConfiguration) (d : Site) :
    normalizedMagnetization ν p b (fun j => σ (j + d)) =
      shift (latticePoint b d) (normalizedMagnetization ν p b σ) := by
  ext f
  let g := SchwartzMap.compSubConstCLM ℝ (latticePoint b d) f
  change (normalization ν p b)⁻¹ * rawMagnetization b (fun j => σ (j+d)) f =
    (normalization ν p b)⁻¹ * rawMagnetization b σ g
  have ht (τ : SpinConfiguration) (u : RealTest) : rawMagnetization b τ u =
      ∑' j, b^3 * spinValue τ j * u (latticePoint b j) := rawMagnetization_apply_eq_tsum hb τ u
  rw [ht,ht]
  apply congrArg ((normalization ν p b)⁻¹ * ·)
  rw [← (Equiv.addRight d).tsum_eq (fun j => b^3 * spinValue σ j * g (latticePoint b j))]
  refine tsum_congr fun j => ?_
  have he : latticePoint b (j + d) - latticePoint b d = latticePoint b j := by
    ext i
    simp only [latticePoint, Pi.sub_apply, Pi.add_apply, Int.cast_add]
    ring
  change _ = b^3 * spinValue σ (j+d) * g (latticePoint b (j+d))
  unfold g
  rw [SchwartzMap.compSubConstCLM_apply, he]
  rfl

theorem continuous_shift_pair (f : RealTest) :
    Continuous (fun t : TemperedField × Point 2 => shift t.2 t.1 f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hsub : Tendsto (fun q : TemperedField × Point 2 => q.1 - t.1) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using (continuous_fst.tendsto t).sub_const t.1
  have hb := ((isCompact_closedBall t.2 1).image (continuous_real_shift f)).isVonNBounded ℝ
  have hl : Tendsto (fun q : TemperedField × Point 2 => shift q.2 (q.1 - t.1) f)
      (𝓝 t) (𝓝 0) := by
    refine tendsto_def.mpr fun V hV => ?_
    filter_upwards [hsub.eventually (ContinuousLinearMap.eventually_nhds_zero_mapsTo hb hV),
      (continuous_snd.tendsto t).eventually_mem (Metric.closedBall_mem_nhds _ zero_lt_one)]
      with q hq hq'
    exact hq (Set.mem_image_of_mem _ hq')
  have hr : Tendsto (fun q : TemperedField × Point 2 => shift q.2 t.1 f)
      (𝓝 t) (𝓝 (shift t.2 t.1 f)) :=
    ((continuous_shift_eval t.1 f).comp continuous_snd).tendsto t
  simpa only [ContinuousAt, map_sub, sub_apply, sub_add_cancel, zero_add]
    using hl.add hr

theorem shifted_cylinder_error (hm : IsSubsequentialScalingLimit ν p a μ)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 z))
    (f : Fin k → RealTest) {G : (Fin k → ℝ) → ℝ} (hG : Continuous G)
    {C : ℝ} (hC : ∀ y, |G y| ≤ C) :
    Tendsto (fun j => ∫ σ, (shiftReading (o j)
      (fun τ => cylinderTest f G (normalizedMagnetization ν p (a j) τ)) σ -
      cylinderTest f G (shift z (normalizedMagnetization ν p (a j) σ))) ^ 2 ∂ν.val.toMeasure)
      atTop (𝓝 0) := by
  let H (ω : TemperedField) (v : Point 2) := cylinderTest f G (shift v ω)
  let A (ω : TemperedField) (v : Point 2) := (H ω v - H ω z) ^ 2
  have hc : Continuous (Function.uncurry H) :=
    hG.comp (continuous_pi fun i => continuous_shift_pair (f i))
  have ha : Continuous (Function.uncurry A) :=
    (hc.sub (hc.comp (continuous_fst.prodMk continuous_const))).pow 2
  have hb (ω v) : |A ω v| ≤ (C+C)^2 := by
    rw [show A ω v = (H ω v - H ω z)^2 from rfl, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((abs_sub _ _).trans ((add_le_add (hC _) (hC _)).trans (le_abs_self _)))
  have ht := UniqueCFT.Report.Lift.tendsto_integral_joint hm ho ha hb
  have he (j : ℕ) (σ : SpinConfiguration) :=
    shifted_field ν p (hm.1.1 j) σ (o j)
  simp only [A, H, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero] at ht
  simpa only [shiftReading, he] using ht

end StressTensor.KernelScale
end
