module

public import StressTensor.IsingIII.OPE.Buffered.Main

/-! Compression between two exterior planes is Lipschitz in the L² norm
of the insertion. The bound depends only on a common positive gap
and the magnetic scaling limit. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (IsMagneticCFTLimit)
open UniqueCFT UniqueCFT.GNS.Spectrum RealTime
open KernelScale (space)

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ d : ℝ} {a : ℕ → ℝ}

/-- A single constant works for every magnetic identification and every
pair of planes at distance at least d from the center, on either side. -/
theorem segment_lipschitz (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) (hd : 0 < d) :
    ∃ B : ℝ, 0 < B ∧ ∀ (M : RealTime.Unit.Model μ R p) (x : Point 2) (l u : ℝ),
      d ≤ |l - x 0| → d ≤ |u - x 0| →
      ∀ (F G : Radial.Ambient (Probe.law μ p))
        (hf : Joint.Capped (μ := Probe.law μ p) F) (hg : Joint.Capped (μ := Probe.law μ p) G),
        F ∈ space (Probe.law μ p) (Metric.ball x (2 * (d / 4))) →
        G ∈ space (Probe.law μ p) (Metric.ball x (2 * (d / 4))) →
        dist (RealTime.segment M (tangent h p ha) hf l u)
          (RealTime.segment M (tangent h p ha) hg l u) ≤ B * dist F G := by
  obtain ⟨B,hB,hcap⟩ := uniform_projection (Probe.full h p) (tangent h p ha) hd
  refine ⟨B,hB,?_⟩
  intro M x l u hl hu F G hf hg hF hG
  have hfg : Joint.Capped (μ := Probe.law μ p) (F - G) := by
    refine ⟨hf.choose + hg.choose, ?_⟩
    filter_upwards [Lp.coeFn_sub F G, hf.choose_spec, hg.choose_spec] with ω he h₁ h₂
    rw [he, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  have hsub (Y : Bulk (Probe.law μ p)) :
      multiplier hf Y - multiplier hg Y = multiplier hfg Y := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (multiplier hf Y) (multiplier hg Y),
      multiplier_ae hf Y, multiplier_ae hg Y, multiplier_ae hfg Y, Lp.coeFn_sub F G]
      with ω he h₁ h₂ h₃ h₄
    rw [he, Pi.sub_apply, h₁, h₂, h₃, h₄, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
  have hp := hcap x (F - G) (Submodule.sub_mem _ hF hG)
  rw [dist_eq_norm, dist_eq_norm]
  apply opNorm_of_matrix (mul_nonneg hB.le (norm_nonneg _))
  intro ξ η
  rw [sub_apply, inner_sub_right, segment_inner, segment_inner,
    ← inner_sub_right, hsub, multiplier_inner]
  let I := M.identification (tangent h p ha)
  have hL : M.receiveIso (tangent h p ha) l ξ ∈ record (Probe.law μ p) (Joint.exterior x d) :=
    plane_exterior (tangent h p ha) x hl (I ξ)
  have hU : M.receiveIso (tangent h p ha) u η ∈ record (Probe.law μ p) (Joint.exterior x d) :=
    plane_exterior (tangent h p ha) x hu (I η)
  have hm := (matrix_bound hfg hp hL hU).2
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map] at hm
  exact hm

end StressTensor.IsingIII.OPE.Buffered
