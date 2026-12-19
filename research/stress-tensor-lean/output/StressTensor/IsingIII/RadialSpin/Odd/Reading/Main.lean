module

public import StressTensor.IsingIII.RadialSpin.Odd.Reading.Exchange
import Mathlib.Tactic.Linarith

/-! The pure magnetic and one-stress readings on round balls, with the
same conversion from the physical magnetic unit in both formulas. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)} {K : MixedKernel}

private theorem cube_gap {x y : Point 2} {s r : ℝ} (hg : 4 * (s+r) < radius (x-y)) :
    s + r < dist x y := by
  rw [dist_eq_norm]
  linarith only [hg, Shear.radius_bound (x-y), norm_nonneg (x-y)]

theorem magnet_moment (hc : Joint.Coherent (data h p ha W))
    (hK : Joint.Represents (data h p ha W) K)
    {n : ℕ} (y : Config 2 n) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, i ≠ j → 4 * (r i + r j) < radius (y i - y j)) :
    (∫ ω, ∏ i, insertAt ((Probe.full h p).isSubsequentialScalingLimit ha)
      (Probe.scale h p) Δ (magnet h p) (y i) (r i) ω ∂(Probe.law η p).toMeasure) =
      (Joint.probeScale η p)⁻¹ ^ n * K 0 n Fin.elim0 y Fin.elim0 := by
  have hrad : Joint.DisjointRadii (Sum.elim (Fin.elim0 : Config 2 0) y) (Sum.elim Fin.elim0 r) := by
    constructor
    · rintro (i | i)
      · exact Fin.elim0 i
      · exact hr i
    rintro (i | i) (j | j) hij
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 j
    · exact cube_gap (hsep i j (fun e => hij (congrArg Sum.inr e)))
  simpa only [Fin.prod_univ_zero, one_mul] using
    mixed_moment h p ha hc hK Fin.elim0 y Fin.elim0 Fin.elim0 r hrad (fun i => Fin.elim0 i)

theorem stress_magnet_moment
    (hW : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (hc : Joint.Coherent (data h p ha W)) (hK : Joint.Represents (data h p ha W) K)
    {n : ℕ} (y : Config 2 n) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hsep : ∀ i j, i ≠ j → 4 * (r i + r j) < radius (y i - y j))
    (x : Point 2) (s : ℝ) (hs : 0 < s) (hxs : ∀ i, 4 * (s + r i) < radius (x - y i))
    (A : Tensor) :
    (∫ ω, insertAt ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
      3 (W A) x s ω * ∏ i, insertAt ((Probe.full h p).isSubsequentialScalingLimit ha)
        (Probe.scale h p) Δ (magnet h p) (y i) (r i) ω ∂(Probe.law η p).toMeasure) =
      (Joint.probeScale η p)⁻¹ ^ n * K 1 n ![x] y ![A] := by
  have hrad : Joint.DisjointRadii (Sum.elim ![x] y) (Sum.elim ![s] r) := by
    constructor
    · rintro (i | i)
      · rw [show i = 0 by omega]
        exact hs
      · exact hr i
    rintro (i | i) (j | j) hij
    · exact (hij (congrArg Sum.inl (show i = j by omega))).elim
    · rw [show i = 0 by omega]
      exact cube_gap (hxs j)
    · rw [show j = 0 by omega, add_comm, dist_comm]
      exact cube_gap (hxs i)
    · exact cube_gap (hsep i j (fun e => hij (congrArg Sum.inr e)))
  simpa only [Fin.prod_univ_one, Matrix.cons_val_zero] using
    mixed_moment h p ha hc hK ![x] y ![A] ![s] r hrad (fun i => hW.mode (![A] i))

end StressTensor.IsingIII.RadialSpin.Odd
end
