module

public import StressTensor.Bump.Main
public import StressTensor.Shear.Matrix.Spin
public import UniqueCFT.Conformal.Domain.TraceKernel
import UniqueCFT.Limit.TestChange

/-! A magnetic bump can approach a fixed exterior record with moving
center and radius simultaneously. The projection stays at the fixed
center, so the same local estimate applies to the whole nearby family. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint UniqueCFT.Radial Submodule
open UniqueCFT.Diamond.Domain.Magnetic.Plane (vector vector_ae)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ μ₀ : FieldLaw}
    {Δ ρ : ℝ} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {V : Point 2 → ℝ → Ambient μ} {G : Ambient μ} {x : Point 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem recenter {r δ : ℝ} {y : Point 2} (hr : 0 < r) (hb : r < δ / 2)
    (hy : dist y x < δ / 2) : IsUnitBumpAt (Bump.centered r y) x δ := by
  have h := Bump.centered_unit hr y
  refine ⟨h.nonneg, h.mass, ?_⟩
  intro w hw
  have hh := Metric.mem_closedBall.mp (h.support hw)
  exact Metric.mem_closedBall.mpr (by linarith [dist_triangle w y x])

theorem bump_projection (h : IsMagneticCFTLimit ν z μ₀ R Δ)
    (hl : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    (hv : MagneticFamily ν p μ z V) (x : Point 2) (hρ : 0 < ρ) :
    Tendsto (fun q : ℝ × Point 2 =>
      (space μ (exterior x ρ)).starProjection
        (probeScale μ₀ p • vector hμ (Bump.centered q.1 q.2)))
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (V x ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hh⟩ := bump_accuracy h hl hs hv x hρ hε
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < δ/2 :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (half_pos hδ)).filter_mono nhdsWithin_le_nhds)
  refine eventually_prod_iff.mpr ⟨_, hr, fun y => dist y x < δ/2,
    Metric.ball_mem_nhds _ (half_pos hδ), ?_⟩
  intro r hr' y hy
  apply hh _ (recenter hr'.1 hr'.2 hy)
  filter_upwards [Lp.coeFn_smul (probeScale μ₀ p) (vector hμ (Bump.centered r y)),
    vector_ae hμ (Bump.centered r y)] with ω hω he
  change (probeScale μ₀ p • vector hμ (Bump.centered r y)) ω = _
  rw [hω, Pi.smul_apply, he, smul_eq_mul]

theorem bump_pair (h : IsMagneticCFTLimit ν z μ₀ R Δ)
    (hl : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    (hv : MagneticFamily ν p μ z V) (hρ : 0 < ρ)
    (hG : G ∈ localSpace μ (exterior x ρ)) :
    Tendsto (fun q : ℝ × Point 2 => ⟪G, vector hμ (Bump.centered q.1 q.2)⟫)
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 ((probeScale μ₀ p)⁻¹ * ⟪G, V x ρ⟫)) := by
  have hc : 0 < probeScale μ₀ p :=
    (UniqueCFT.full_weak_limit_scale h.1.1 h.2.1.nonzero p).1
  have ht := (tendsto_const_nhds (x := G)).inner (𝕜 := ℝ) (bump_projection hμ h hl hs hv x hρ)
  refine (ht.const_mul (probeScale μ₀ p)⁻¹).congr fun q => ?_
  rw [← inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (show G ∈ space μ (exterior x ρ) from hG),
    real_inner_smul_right, inv_mul_cancel_left₀ hc.ne']

end StressTensor.Color
end
