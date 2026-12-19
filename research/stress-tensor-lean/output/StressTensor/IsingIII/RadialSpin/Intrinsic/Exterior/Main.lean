module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Reading.Main
import StressTensor.IsingIII.RadialSpin.Odd.Flow.Group
import Mathlib.Tactic.Linarith

/-! Reading a stress component at the origin against exterior magnetic points.
The variance conversion cancels on all magnetic legs, including an empty family. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)} {K : MixedKernel}
    {n : ℕ} {Y : Config 2 n}

theorem exterior_mode {u : Space (Probe.law η p)} {d r s : ℝ}
    (hu : Mode (Probe.scale h p) d u) (hr : 0 < r) (hr' : r ≤ 1) (hs : 0 < s)
    (ho : ∀ i, 1 + s ≤ radius (Y i)) (hd : ∀ i j, i ≠ j → 2 * s ≤ radius (Y i - Y j)) :
    ⟪exterior h p ha Y, u⟫ =
      ⟪Odd.insertAt ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
        d u 0 r, exteriorProduct h p ha Y s⟫ := by
  have hG := exteriorProduct_outside h p ha hs ho
  rw [← outsideAt_zero] at hG
  rw [exterior_eq h p ha hs ho hd, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    real_inner_comm, Odd.insert_pair ((Probe.full h p).isSubsequentialScalingLimit ha)
      (Probe.conformal h p) hu hr hr' hG]
  simp only [Odd.insertAt, place_apply, Real.log_one, neg_zero, move_zero, shiftLp_zero,
    Real.one_rpow, inv_one, one_smul]

theorem exterior_stress
    (hW : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (hc : Joint.Coherent (data h p ha W)) (hK : Joint.Represents (data h p ha W) K)
    (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i)) (A : Tensor) :
    ⟪exterior h p ha Y, W A⟫ = K 1 n ![0] Y ![A] := by
  obtain ⟨s, ⟨hs, ho, hd⟩, hg⟩ := ((exterior_small hi hy).and
    (Odd.eventually_flowGroup isOpen_univ hi (fun _ => Set.mem_univ _))).exists
  have hsep (i j : Fin n) (hij : i ≠ j) : 4 * (s + s) < radius (Y i - Y j) := by
    linarith only [hg.apart i j hij]
  have hxs (i : Fin n) : 4 * (s + s) < radius (0 - Y i) := by
    rw [radius_sub, sub_zero]
    linarith only [hg.small, hy i]
  rw [exterior_mode h p ha (hW.mode A) hs (by linarith only [hg.small]) hs ho hd,
    exteriorProduct_inner, Odd.stress_magnet_moment h p ha hW hc hK Y (fun _ => s)
      (fun _ => hs) hsep 0 s hs hxs A, inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero n (Probe.probeScale_pos h p).ne')]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
