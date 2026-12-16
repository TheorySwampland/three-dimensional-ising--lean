module

public import UniqueCFT.Lattice.Inner.Crown.Coordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interchange the moving label and radius integrals. Bounds on
fixed-X sweeps are now integrated on one common interval of length
at most twice the base radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm.PolygonLabel

open Filter MeasureTheory Set Real QFTModel.Ising3D
open Geometry.Crown

variable (ν : CriticalState) {v r N K : ℝ} {n : ℕ}

private theorem area_div {a : ℝ} (ha : ‖a‖ ≤ areaRate n * r^2)
    (hN : 0 < N) (hr : r ∈ Icc N (2*N)) : ‖a/r‖ ≤ areaRate n * (2*N) := by
  have hp := hN.trans_le hr.1
  rw [norm_div,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
  rw [pow_two,← mul_assoc] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr.2 (areaRate_nonneg n)) hp.le)

theorem meanSeam_integrable (hn : 256 ≤ n) (v : ℝ) (hN : 0 < N) :
    IntegrableOn (fun r => meanSeam ν n v r / r) (Icc N (2*N)) :=
  Integrable.of_bound ((meanSeam_measurable ν hn v).div measurable_id).aestronglyMeasurable
    (areaRate n * (2*N)) ((ae_restrict_mem measurableSet_Icc).mono fun _ hr =>
      area_div (meanSeam_bound ν n v _) hN hr)

theorem joint_seam (hn : 256 ≤ n) (hN : 0 < N) :
    Integrable (fun z : ℝ × ℝ => rawSeam ν n z.1 z.2 / z.1)
      ((volume.restrict (Icc N (2*N))).prod (volume.restrict (crossSection n N))) := by
  unfold crossSection
  refine Integrable.of_bound ((rawSeam_measurable ν hn).div
    measurable_fst).aestronglyMeasurable (areaRate n * (2*N)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
    with z hz
  exact area_div (rawSeam_bound ν n z.1 z.2) hN hz

theorem exchange_seam (hn : 256 ≤ n) (hv : v ∈ Ioc (0:ℝ) 1)
    (hl : v ^ (-(8:ℝ)) ≤ (n:ℝ)) (hN : 0 < N) (hK : 0 ≤ K)
    (h : ∀ X ∈ crossSection n N, (∫ r in Icc N (2*N), rawSeam ν n r X / r) ≤ K) :
    (∫ r in Icc N (2*N), meanSeam ν n v r / r) ≤ 2*(n:ℝ)*K := by
  have hi := meanSeam_integrable ν hn v hN
  have hj := joint_seam ν hn hN
  have hx := integral_mono_ae (hi.const_mul N) (hj.integral_prod_left.const_mul (n:ℝ))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hr => abscissa_bound ν hn hv hl hN hr)
  rw [integral_const_mul,integral_const_mul,integral_integral_swap
    (f := fun r X => rawSeam ν n r X / r) hj] at hx
  have he : MeasurableSet (crossSection n N) := measurableSet_Icc
  have hc : IntegrableOn (fun _ => K) (crossSection n N) := by
    unfold crossSection
    exact integrable_const _
  have hu := integral_mono_ae hj.integral_prod_right hc
    ((ae_restrict_mem he).mono fun X hX => h X hX)
  rw [setIntegral_const,smul_eq_mul,crossSection,Real.volume_real_Icc] at hu
  have hw : max (2*N-2*N*sin (angle n)) 0 ≤ 2*N :=
    max_le (sub_le_self _ (mul_nonneg (by positivity) (sine_bounds hn).1)) (by positivity)
  apply le_of_mul_le_mul_left _ hN
  exact (hx.trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_right hw hK)) (Nat.cast_nonneg n))).trans_eq (by ring)

end UniqueCFT.Selection.FiniteArm.PolygonLabel
end
