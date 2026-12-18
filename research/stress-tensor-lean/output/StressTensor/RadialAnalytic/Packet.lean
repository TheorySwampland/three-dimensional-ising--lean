module

public import StressTensor.Joint.Probe.Product
public import StressTensor.Shear.Matrix.Bound
public import StressTensor.Shear.Fusion.Record
public import StressTensor.RadialAnalytic.Main
import Mathlib.Tactic.Ring

/-! Multiplication by a fixed bounded reading is a bounded symmetric
operator on the ambient real L² space. After recording a pair on a
larger sphere, a disjoint interior reading may first be projected onto
a small sphere enclosing just that reading. -/

@[expose] public section
noncomputable section
namespace StressTensor.RadialAnalytic

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Joint Joint.Probe Shear.Element
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {c z : Point 2} {m : Space μ} {F G Y : Ambient μ}

theorem packet_adjoint (hF : Capped (μ := μ) F) (G Y : Ambient μ) :
    ⟪Y,packet (μ := μ) F G⟫ = ⟪G,packet (μ := μ) F Y⟫ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [packet_ae hF G,packet_ae hF Y] with ω h₁ h₂
  rw [Real.inner_apply,Real.inner_apply,h₁,h₂]
  ring

theorem packet_norm (hF : ∀ᵐ ω ∂μ.toMeasure, |F ω| ≤ R) (G : Ambient μ) :
    ‖packet (μ := μ) F G‖ ≤ R * ‖G‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hF,packet_ae (μ := μ) (F := F) ⟨R,hF⟩ G] with ω h₁ h₂
  rw [h₂,norm_mul,Real.norm_eq_abs (F ω)]
  exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

theorem packet_map (hF : Capped (μ := μ) F) :
    ∃ L : Ambient μ →L[ℝ] Ambient μ, ∀ G, L G = packet (μ := μ) F G := by
  let l : Ambient μ →ₗ[ℝ] Ambient μ := {
    toFun G := packet (μ := μ) F G
    map_add' G Y := by
      apply ext_inner_left ℝ
      intro Z
      rw [inner_add_right, packet_adjoint hF (G+Y) Z,packet_adjoint hF G Z,
        packet_adjoint hF Y Z,inner_add_left]
    map_smul' c G := by
      apply ext_inner_left ℝ
      intro Z
      rw [RingHom.id_apply,real_inner_smul_right,packet_adjoint hF (c • G) Z,packet_adjoint hF G Z,
        real_inner_smul_left]
  }
  obtain ⟨C,hC⟩ := hF
  exact ⟨l.mkContinuous C (packet_norm (μ := μ) (F := F) hC),fun _ => rfl⟩

include hμ in
theorem shell_project (hr : 0 < r) (hR : 0 < R) (hc : r + radius c ≤ R)
    (hF : Capped (μ := μ) F) (hf : F ∈ localSpace μ (outsideAt c r))
    (hg : G ∈ localSpace μ (insideAt c r)) :
    shell hcf.1 R (packet (μ := μ) F G) =
      shell hcf.1 R (packet (μ := μ) F ((sphereAt μ c r).starProjection G)) := by
  apply ext_inner_right ℝ
  intro y
  have hy := place_outside hμ hcf.1 0 hR (below_outside μ y.property)
  have hz := localSpace_mono μ (outsideAt_subset (c := c) (d := 0)
    (r := r) (s := R) (by simpa using hc)) hy
  have hp := packet_local hF hf hz
  rw [Shear.Fusion.shell_zero hμ,Shear.Fusion.shell_zero hμ,
    packet_adjoint hF G,packet_adjoint hF ((sphereAt μ c r).starProjection G),
    separation_at hμ hcf c hr G hg _ hp,
    ← inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr ((sphereAt μ c r).starProjection_apply_mem G)]

theorem point_project (hm : Mode hcf.1 Δ m) (hr : 0 < r) (hs : 0 < s)
    (hz : s + radius z ≤ 1) (c : Point 2) :
    (sphereAt μ c r).starProjection (point hμ hcf.1 m (c + r • z) (r*s)) =
      (r^Δ)⁻¹ • place hμ hcf.1 c r (fieldAt hμ hcf.1 Δ m z).val := by
  rw [point,map_smul,← place_comp hμ hcf.1 hr hs,place_projection hμ hcf.1 c hr,
    fieldAt_eq hμ hcf hm hs hz, Submodule.coe_smul_of_tower,map_smul,
    Real.mul_rpow hr.le hs.le,mul_inv,smul_smul]
  rfl

end StressTensor.RadialAnalytic
end
