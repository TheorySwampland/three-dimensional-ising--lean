module

public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action
import StressTensor.KernelScale.Normalized

/-! Strong continuity for uniformly bounded multipliers on magnetic L². -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {X : Type*} [TopologicalSpace X]
    {U F G : X → Ambient μ} {C : ℝ}

open Joint.Probe (packet packet_ae)

theorem packet_sub_bound {A : Ambient μ} (hA : ∀ᵐ ω ∂μ.toMeasure, |A ω| ≤ C)
    (B D : Ambient μ) :
    ‖packet (μ := μ) A B - packet (μ := μ) A D‖ ≤ C * ‖B - D‖ := by
  obtain ⟨L, hL⟩ := RadialAnalytic.packet_map (μ := μ) (F := A) ⟨C, hA⟩
  rw [← hL, ← hL, ← map_sub, hL]
  exact RadialAnalytic.packet_norm (μ := μ) (F := A) hA _

/-- Approximation by bounded readings is uniform in the multiplier. -/
theorem packet_continuous_left (hU : Continuous U)
    (hC : ∀ t, ∀ᵐ ω ∂μ.toMeasure, |U t ω| ≤ C) (B : Ambient μ) :
    Continuous (fun t => packet (μ := μ) (U t) B) := by
  obtain ⟨D, hD, ht⟩ := mem_closure_iff_seq_limit.mp (KernelScale.dense_bounded μ B)
  have hl : TendstoUniformly (fun n t => packet (μ := μ) (U t) (D n))
      (fun t => packet (μ := μ) (U t) B) atTop := by
    have hn := (ht.const_sub B).norm.const_mul C
    simp only [sub_self, norm_zero, mul_zero] at hn
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hn.eventually (gt_mem_nhds hε)] with n hn
    intro t
    rw [dist_eq_norm]
    exact (packet_sub_bound (hC t) B (D n)).trans_lt hn
  refine hl.continuous (Eventually.of_forall fun n => ?_).frequently
  obtain ⟨R, _, hR⟩ := hD n
  obtain ⟨L, hL⟩ := RadialAnalytic.packet_map (μ := μ) (F := D n) ⟨R, hR⟩
  refine (L.continuous.comp hU).congr fun t => ?_
  rw [Function.comp_apply, hL]
  apply Lp.ext
  filter_upwards [packet_ae (μ := μ) (F := D n) ⟨R, hR⟩ (U t),
    packet_ae (μ := μ) (F := U t) ⟨C, hC t⟩ (D n)] with ω h₁ h₂
  rw [h₁, h₂, mul_comm]

theorem packet_continuous (hU : Continuous U)
    (hC : ∀ t, ∀ᵐ ω ∂μ.toMeasure, |U t ω| ≤ C) (hF : Continuous F) :
    Continuous (fun t => packet (μ := μ) (U t) (F t)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ht := (packet_continuous_left hU hC (F x)).tendsto x
  have hn := ((hF.tendsto x).sub_const (F x)).norm.const_mul C
  simp only [sub_self, norm_zero, mul_zero] at hn
  have hd : Tendsto (fun t => packet (μ := μ) (U t) (F t) - packet (μ := μ) (U t) (F x))
      (𝓝 x) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => packet_sub_bound (hC t) _ _) hn
  simpa only [ContinuousAt, sub_add_cancel, zero_add] using hd.add ht

theorem bind_continuous_left (hU : Continuous U)
    (hC : ∀ t, ∀ᵐ ω ∂μ.toMeasure, |U t ω| ≤ C) (B D : Ambient μ) :
    Continuous (fun t => bind (U t) B D) :=
  (packet_continuous_left hU hC B).inner (𝕜 := ℝ) continuous_const

theorem bind_continuous_all (hU : Continuous U)
    (hC : ∀ t, ∀ᵐ ω ∂μ.toMeasure, |U t ω| ≤ C) (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun t => bind (U t) (F t) (G t)) :=
  (packet_continuous hU hC hF).inner (𝕜 := ℝ) hG

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {Δ d : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ) {u : Space μ}

theorem bind_insert_continuous (hu : Mode hs d u) (r : ℝ) (B D : Ambient μ) :
    Continuous (fun x => bind (insertAt hμ hs d u x r) B D) := by
  obtain ⟨C, _, hC⟩ := insert_bound hμ hs hu r
  exact bind_continuous_left (insert_continuous hμ hs d u r) hC B D

end StressTensor.IsingIII.RadialSpin.Odd
end
