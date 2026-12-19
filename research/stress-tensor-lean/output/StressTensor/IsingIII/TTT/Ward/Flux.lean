module

public import StressTensor.IsingIII.TTT.Ward.Charge
public import StressTensor.IsingIII.TTT.Ward.Limit
public import StressTensor.IsingIII.TTT.Ward.Window

/-! A reflected stress at inverse distance t sees the same dilation
charge for every sufficiently small positive t. Its normalized integral
extends to t = 0. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Filter Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open scoped Topology

open DilationCharge
open StressTensor.ThreePoint (scaled_radius)

variable {K : Kernel} {C : ℝ} {S : Set (Point 2)} {H : Point 2 → Tensor} {f : RealTest}

/-- The reflected spectator normalization cancels its distance exactly,
before taking the limit. -/
theorem charge_far (h : IsAdmissible K) (hq : HasTTCharge K C)
    (hb : ∀ u ∈ S, u ≠ 0 ∧ radius u ≤ 2) (hs : ∀ u ∉ S, H u = 0)
    (he : ∀ u, strainWindow f 0 u = H u)
    (hf : ∀ y : Point 2, 2 < radius y → IsCutoff (m := 0) f 0 ![y] Fin.elim0)
    (B : Tensor) (hB : B.IsSymm) (htB : B.trace = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∫ u, far K t u (H u) B) = 3 * C * contract B B := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by positivity : (0 : ℝ) < 2⁻¹))] with t ht ht'
  change 0 < t at ht
  have hp := inv_pos.mpr ht
  have hr : radius (t⁻¹ • pole) = t⁻¹ := by rw [scaled_radius hp, pole_radius, mul_one]
  have hy : 2 < radius (t⁻¹ • pole) := by
    rw [hr, lt_inv_comm₀ zero_lt_two ht]
    exact ht'
  have hq' := hq _ (smul_ne_zero hp.ne' pole_ne) B hB htB f (hf _ hy)
  simp only [he, hr, reflection_scale hp.ne'] at hq'
  have hfun (u : Point 2) : far K t u (H u) B =
      (t⁻¹) ^ 6 * K ![u, 0, t⁻¹ • pole] ![H u, B, transform (inversionMatrix pole) B] := by
    by_cases hu : u ∈ S
    · exact (far_eq h ht (hb u hu).1
        (fun hu' => (hb u hu).2.not_gt (hu'.symm ▸ hy)) (H u) B).symm
    rw [hs u hu, far_zero, MultilinearMap.map_coord_zero _ (0 : Fin 3) (by rfl), mul_zero]
  simp_rw [hfun]
  rw [integral_const_mul, hq']
  field_simp

/-- The diagonal charge at infinite spectator distance, proved from the
finite charge and joint continuity on the compact strain support. -/
theorem integral_charge (h : IsAdmissible K) (hq : HasTTCharge K C) (hc : IsCompact S)
    (hb : ∀ u ∈ S, u ≠ 0 ∧ radius u ≤ 2) (hH : Continuous H) (hs : ∀ u ∉ S, H u = 0)
    (he : ∀ u, strainWindow f 0 u = H u)
    (hf : ∀ y : Point 2, 2 < radius y → IsCutoff (m := 0) f 0 ![y] Fin.elim0)
    (B : Tensor) (hB : B.IsSymm) (htB : B.trace = 0) :
    (∫ u, far K 0 u (H u) B) = 3 * C * contract B B := by
  have hl := integral_far h hc (fun u hu => (hb u hu).1) hH hs B
  exact tendsto_nhds_unique (hl.congr' (charge_far h hq hb hs he hf B hB htB)) tendsto_const_nhds

end StressTensor.IsingIII.TTT.Ward
end
