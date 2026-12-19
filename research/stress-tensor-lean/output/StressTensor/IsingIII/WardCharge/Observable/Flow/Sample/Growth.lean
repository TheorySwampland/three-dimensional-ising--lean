module

public import StressTensor.IsingIII.Deformation.Variation.Action

/-! Outside the compact support of the velocity, the flow agrees locally
with the identity. Both the displacement and the density correction are
therefore compactly supported. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {v : Fin 3 → RealTest} (B : Deformation.Variation.Motion v) (hv : IsCompactFamily v)

private theorem fixed_off_velocity (t : ℝ) {x : Point 2}
    (hx : x ∉ ⋃ i, tsupport ⇑(v i)) : B.φ t x = x := by
  apply B.fixed
  funext i
  exact image_eq_zero_of_notMem_tsupport (f := ⇑(v i))
    (fun hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩))

include hv

theorem flow_growth (t : ℝ) : Function.HasTemperateGrowth ⇑(B.φ t) := by
  have hc : HasCompactSupport (⇑(B.φ t) - id) := by
    have hK : IsCompact (⋃ i, tsupport ⇑(v i)) := isCompact_iUnion fun i => hv i
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
    by_contra h
    exact hx (sub_eq_zero.mpr (fixed_off_velocity B t h))
  simpa only [sub_add_cancel] using
    (hc.hasTemperateGrowth ((B.smooth_time t).sub contDiff_id)).add
      Function.HasTemperateGrowth.id

theorem weight_growth (Δ t : ℝ) : Function.HasTemperateGrowth (B.weight Δ t) := by
  have hc : HasCompactSupport (B.weight Δ t - fun _ => (1 : ℝ)) := by
    have hK : IsCompact (⋃ i, tsupport ⇑(v i)) := isCompact_iUnion fun i => hv i
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
    by_contra h
    have he : ⇑(B.φ t) =ᶠ[𝓝 x] ⇑(B.φ 0) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h] with y hy
      exact (fixed_off_velocity B t hy).trans (B.zero y).symm
    apply hx
    change B.weight Δ t x - 1 = 0
    rw [sub_eq_zero, Deformation.Variation.Motion.weight, Deformation.Variation.Motion.jac,
      he.fderiv_eq]
    exact B.weight_zero Δ x
  have hd : ContDiff ℝ ∞ (B.weight Δ t) :=
    (B.weight_smooth Δ).comp (contDiff_const.prodMk contDiff_id)
  simpa only [sub_add_cancel] using
    (hc.hasTemperateGrowth (hd.sub contDiff_const)).add (Function.HasTemperateGrowth.const 1)

theorem flow_lower_bound (t : ℝ) :
    ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖B.φ t x‖) ^ k := by
  have hK : IsCompact (⋃ i, tsupport ⇑(v i)) := isCompact_iUnion fun i => hv i
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨1, max 1 R, fun x => ?_⟩
  rw [pow_one]
  by_cases h : x ∈ ⋃ i, tsupport ⇑(v i)
  · exact ((hR x h).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _))
        (le_add_of_nonneg_right (norm_nonneg _)))
  · rw [fixed_off_velocity B t h]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
