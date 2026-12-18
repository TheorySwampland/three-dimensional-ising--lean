module

public import StressTensor.Sign.Geometry
import StressTensor.Moving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sign of the fusion amplitude comes from a single transverse
configuration. It does not require any sign condition on the lattice template. -/

@[expose] public section
noncomputable section
namespace StressTensor.Sign

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (radius_sq_eq_dotProduct)
open UniqueCFT.Radial (axis radius_axis axis_dot axis_other)
open StressTensor.Measurement (shear shear_contract shear_symmetric shear_trace shear_norm)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {Δ c C r : ℝ} {K : MixedKernel} {u e : Point 2}

variable {d : ℝ}

private theorem orthogonal (i j : Fin 3) (h : i ≠ j) : axis i ⬝ᵥ axis j = 0 := by
  rw [axis_dot, axis_other h.symm]

private theorem pair_eq (h3 : ThreePoint.HasThreePoint Δ K d)
    (he : radius e = 1) (ho : axis 2 ⬝ᵥ e = 0) (hr : 0 < r) :
    Primary.pair Δ K ![axis 2] (Fin.elim0 : Config 2 0) ![shear] 0 e r =
      (8 * d * r^3 / (1 + r^2)^3) * (e 0 ^ 2 - e 1 ^ 2) -
        K 1 0 ![axis 2] Fin.elim0 ![shear] := by
  have hp (x y : Point 2) :
      (Fin.cons x (Fin.cons y (Fin.elim0 : Config 2 0)) : Config 2 2) = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨hx, hy, hxy⟩ := transverse_distinct (radius_axis 2) he ho hr
  have hpow : (2*r) ^ (3 - 2 * Δ) = (2*r)^3 / (2*r)^(2*Δ) := by
    rw [Real.rpow_sub (by positivity)]
    norm_num
  have hpow' : 0 < (2*r)^(2*Δ) := by positivity
  have heval : contract shear (vecMulVec e e - (1/3:ℝ) • (1:Tensor)) =
      e 0 ^ 2 - e 1 ^ 2 := by
    rw [shear_contract]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul]
    ring
  rw [Primary.pair_zero, Primary.centered, hp, h3 _ _ _ hx hy hxy,
    transverse_product (radius_axis 2) he ho, antipodal_distance he hr,
    three_tensor (radius_axis 2) he ho hr, heval, hpow]
  congr 1
  field_simp
  ring

theorem difference (h3 : ThreePoint.HasThreePoint Δ K d) (hr : 0 < r) :
    (Primary.pair Δ K ![axis 2] (Fin.elim0 : Config 2 0) ![shear] 0 (axis 0) r -
     Primary.pair Δ K ![axis 2] (Fin.elim0 : Config 2 0) ![shear] 0 (axis 1) r) / r^3 =
    16 * d / (1 + r^2)^3 := by
  rw [pair_eq h3 (radius_axis 0) (orthogonal _ _ (by decide)) hr,
    pair_eq h3 (radius_axis 1) (orthogonal _ _ (by decide)) hr, sub_sub_sub_cancel_right]
  norm_num [axis, Pi.single_apply]
  field_simp
  ring

theorem transverse_head (ht : HasStressTwoPoint ν z ℓ C K) :
    Primary.head K ![axis 2] (Fin.elim0 : Config 2 0) ![shear] 0
      (Primary.shear (axis 0) (axis 1)) = 2*C := by
  have h := (ht (axis 2) (unit_ne (radius_axis 2)) shear shear shear_symmetric shear_trace
    shear_symmetric shear_trace).1
  rw [radius_axis, one_pow, div_one, transverse_inversion, shear_norm, mul_comm C] at h
  rw [polarized]
  exact h

/-- The exact ratio even before imposing the Ward normalization. -/
theorem ratio (hf : Primary.Fusion Δ K c) (h3 : ThreePoint.HasThreePoint Δ K d)
    (ht : HasStressTwoPoint ν z ℓ C K) : c * C = 8 * d := by
  have hs : IsSeparated (Fin.cons 0 ![axis 2]) (Fin.elim0 : Config 2 0) :=
    separated_pair (unit_ne (radius_axis 2))
  have hl := hf ![axis 2] (Fin.elim0 : Config 2 0) 0 hs ![shear] (axis 0) (axis 1)
    (radius_axis 0) (radius_axis 1) (orthogonal _ _ (by decide))
  rw [transverse_head ht] at hl
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => 16 * d / (1 + r^2)^3) (𝓝[>] 0) (𝓝 (16 * d)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := 16*d)).div
      (((h0.pow 2).const_add 1).pow 3) (by norm_num)
  have h := tendsto_nhds_unique hl (hlim.congr' (eventually_mem_nhdsWithin.mono
    (fun _ hr => (difference h3 hr).symm)))
  linarith

theorem coefficient (hf : Primary.Fusion Δ K c) (h3 : HasMagneticThreePoint Δ K)
    (ht : HasStressTwoPoint ν z ℓ C K) : c * C = -(3 * Δ) / Real.pi := by
  rw [ratio hf ((ThreePoint.normalized_iff Δ K).mp h3) ht]
  ring

theorem negative (hf : Primary.Fusion Δ K c) (h3 : HasMagneticThreePoint Δ K)
    (ht : HasStressTwoPoint ν z ℓ C K) (hd : 0 < Δ) (hC : 0 < C) : c < 0 := by
  have h : c * C < 0 := by
    rw [coefficient hf h3 ht]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) Real.pi_pos
  exact neg_of_mul_neg_left h hC.le

end StressTensor.Sign
end
