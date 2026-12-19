module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Motion.Product
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Motion.Projection
public import UniqueCFT.Conformal.Radial.TurnAction

/-! Exact radial evolution and plane rotations of exterior magnetic
states. A common admissible radius is transported together with the
points, so no interchange with a limit of random variables is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {n : ℕ} {Y : Config 2 n} {r : ℝ}

/-- Moving exterior points out by a factor of 1/r induces inward
semigroup time -log r and one magnetic weight per point. -/
theorem exterior_scale (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (hr : 0 < r) (hr' : r ≤ 1) :
    exterior h p ha (fun i => r⁻¹ • Y i) =
      (r^Δ)^n • S (Probe.scale h p) (-Real.log r) (exterior h p ha Y) := by
  obtain ⟨s, hs, ho, hd⟩ := (exterior_small hi hy).exists
  have hri := inv_pos.mpr hr
  have ho' (i) : 1 + r⁻¹ * s ≤ radius (r⁻¹ • Y i) := by
    rw [radius_scale hri]
    have he := mul_le_mul_of_nonneg_left (ho i) hri.le
    rw [mul_add, mul_one] at he
    exact (add_le_add ((one_le_inv₀ hr).mpr hr') le_rfl).trans he
  have hd' (i j) (hij : i ≠ j) : 2 * (r⁻¹ * s) ≤ radius (r⁻¹ • Y i - r⁻¹ • Y j) := by
    rw [← smul_sub, radius_scale hri, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd i j hij) hri.le
  have hp := project_outward ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) (neg_nonneg.mpr (Real.log_nonpos hr.le hr'))
    (exteriorProduct_outside h p ha hs ho)
  rw [neg_neg] at hp
  rw [exterior_eq h p ha (Y := fun i => r⁻¹ • Y i) (mul_pos hri hs) ho' hd',
    exterior_eq h p ha hs ho hd, exteriorProduct_scale h p ha Y hr hs, map_smul]
  exact congrArg ((r^Δ)^n • ·) hp

theorem exterior_reflect (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i)) (v : Point 2) :
    exterior h p ha (fun i => (mirror v).motion (Y i)) =
      reflect ((Probe.full h p).isSubsequentialScalingLimit ha) v (exterior h p ha Y) := by
  obtain ⟨s, hs, ho, hd⟩ := (exterior_small hi hy).exists
  have ho' (i) : 1 + s ≤ radius ((mirror v).motion (Y i)) := by
    rw [mirror_radius]
    exact ho i
  have hd' (i j) (hij : i ≠ j) :
      2 * s ≤ radius ((mirror v).motion (Y i) - (mirror v).motion (Y j)) := by
    rw [← mirror_sub, mirror_radius]
    exact hd i j hij
  rw [exterior_eq h p ha (Y := fun i => (mirror v).motion (Y i)) hs ho' hd',
    exterior_eq h p ha hs ho hd, exteriorProduct_reflect, project_reflect _ (Probe.scale h p)]

theorem exterior_turn (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (i j : Fin 3) (t : ℝ) :
    exterior h p ha (fun k => planeTurn i j t (Y k)) =
      turn ((Probe.full h p).isSubsequentialScalingLimit ha) i j t (exterior h p ha Y) := by
  have hi' : Function.Injective (fun k => (mirror (axis j)).motion (Y k)) := by
    intro k l he
    apply hi
    simpa only [mirror_twice] using congrArg (mirror (axis j)).motion he
  have hy' (k) : 1 < radius ((mirror (axis j)).motion (Y k)) := by
    rw [mirror_radius]
    exact hy k
  simp only [planeTurn, turn_apply]
  rw [exterior_reflect h p ha hi' hy', exterior_reflect h p ha hi hy]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
