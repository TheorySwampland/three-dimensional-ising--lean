module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Main
public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity
public import UniqueCFT.Conformal.Radial.Chart

/-! Rotating the inverted chart gives the chart of the reflected word,
with the Kelvin factor absorbed into the length scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory UniqueCFT
open Filter Set
open scoped Topology
open UniqueCFT.GNS.Spectrum DoubleCone

variable {n : ℕ} {Y : Config 2 n} {z : Point 2}

theorem turn_kj (hn : z ≠ 0) (hz : z ≠ ex) :
    ![k (Kelvin.inv z) 1, -k (Kelvin.inv z) 0, k (Kelvin.inv z) 2] =
      h (Wick.timeMirror.motion z) := by
  rw [k_inv hn hz, show Wick.timeMirror.motion z = theta z from Radial.Chart.mirror_apply z,
    h_theta]
  simp [k, theta]

theorem scale_timeMirror (z : Point 2) :
    euclideanScale (Wick.timeMirror.motion z) = euclideanScale z := by
  rw [show Wick.timeMirror.motion z = theta z from Radial.Chart.mirror_apply z,
    euclideanScale_theta]

/-- The exterior Kelvin factor cancels the change in the chart scale. -/
theorem scale_kj_rpow (hn : z ≠ 0) (hz : z ≠ ex) (Δ : ℝ) :
    radius z ^ (-2 * Δ) * euclideanScale (Kelvin.inv z) ^ Δ =
      euclideanScale (Wick.timeMirror.motion z) ^ Δ := by
  have hp := radius_pos_of_ne z hn
  have he : radius z ^ (2 * Δ) = (radius z ^ 2) ^ Δ := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul hp.le 2 Δ
  rw [scale_timeMirror, euclideanScale_inv hn, Real.mul_rpow (sq_nonneg _) (euclideanScale_pos hz).le,
    neg_mul, Real.rpow_neg hp.le, ← he, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hp _).ne']

theorem box_timeMirror (hY : Y ∈ box n) {r : ℝ} (hr : 0 < r) :
    (∀ i, 0 < Wick.timeMirror.motion (r⁻¹ • Y i) 0) ∧
      StrictMono (fun i => Wick.timeMirror.motion (r⁻¹ • Y i) 0) := by
  simp only [Radial.Chart.mirror_apply, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
    ← mul_neg]
  exact ⟨fun i => mul_pos (inv_pos.mpr hr) (two_pos.trans (box_time hY i)),
    fun _ _ hij => mul_lt_mul_of_pos_left (box_strictMono hY hij) (inv_pos.mpr hr)⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
