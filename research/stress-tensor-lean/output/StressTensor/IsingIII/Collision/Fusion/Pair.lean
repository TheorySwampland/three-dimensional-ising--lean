module

public import StressTensor.IsingIII.Collision.Fusion.Geometry
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Definition
import StressTensor.Spin.Main
import StressTensor.Sampling
import Mathlib.Tactic.FieldSimp

/-! Identify the two separated four-point readings at the full physical
pair distance, using the same magnetic witness in both terms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Fusion

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open QFTInfra.WightmanAxiom (WightmanFamily)
open MagneticPair

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {ℓ : ℝ × ℝ} {L : MixedKernel} {K : CorrelationKernel}

theorem normalized_four (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K) (hL : HasSeparatedLimit ν z ℓ L)
    {p e y w : Point 2} {r : ℝ}
    (hs : IsSeparated (k := 0) Fin.elim0
      (Fin.cons (p + (r / 2) • e) (Fin.cons (p - (r / 2) • e) ![y, w]))) :
    normalizedPair Δ L (k := 0) Fin.elim0 ![y, w] Fin.elim0 p e r =
      r ^ (2 * Δ) * K 4 ![p + (r / 2) • e, p - (r / 2) • e, y, w] := by
  have he := magnetic_kernel_eq h hK hL (separated_iff.mp hs).2.1
  unfold magneticKernel at he
  rw [normalizedPair, he]
  congr 2

theorem scaling (Δ : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (A B : ℝ) :
    s ^ (2 * Δ) / s ^ 3 * (A - B) =
      r ^ (3 - 2 * Δ) * (((s * r) ^ (2 * Δ) * A - (s * r) ^ (2 * Δ) * B) / (s * r) ^ 3) := by
  have hne := (Real.rpow_pos_of_pos hr (2 * Δ)).ne'
  rw [Real.rpow_sub hr, Real.mul_rpow hs.le hr.le, ← mul_sub, mul_pow]
  norm_num
  field_simp

/-- The separation threshold in the pair estimate works for both
opposite choices of the reflected coordinate. -/
theorem contrast_eq (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K) (hL : HasSeparatedLimit ν z ℓ L)
    {x : Space} {t : ℝ} (ht : 0 < t) (hu : 0 < radius (x 1))
    (hs : ∀ e : Point 2, radius e = 1 → IsSeparated (k := 0) Fin.elim0
      (Fin.cons (x 0 + (2 * t * radius (x 1) / 2) • e)
        (Fin.cons (x 0 - (2 * t * radius (x 1) / 2) • e) ![x 2, x 3]))) :
    contrast K Δ t x =
      radius (x 1) ^ (3 - 2 * Δ) *
        ((normalizedPair Δ L (k := 0) Fin.elim0 ![x 2, x 3] Fin.elim0 (x 0)
            (direction (x 1)) (2 * t * radius (x 1)) -
          normalizedPair Δ L (k := 0) Fin.elim0 ![x 2, x 3] Fin.elim0 (x 0)
            (direction (reflect (x 1))) (2 * t * radius (x 1))) /
          (2 * t * radius (x 1)) ^ 3) := by
  have hv : 0 < radius (reflect (x 1)) := by rwa [radius_reflect]
  have ho := offset hv t
  rw [radius_reflect] at ho
  rw [normalized_four h hK hL (hs _ (radius_direction hu)),
    normalized_four h hK hL (hs _ (radius_direction hv)), ho, offset hu, contrast]
  exact scaling Δ (mul_pos zero_lt_two ht) hu _ _

end StressTensor.IsingIII.Collision.Fusion
end
