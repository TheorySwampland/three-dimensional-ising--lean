module

public import StressTensor.IsingIII.OPE.Buffered.Estimate
public import StressTensor.IsingIII.RealTime.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complex L² vectors on both sides of the insertion. Exchange the
conditional prediction before applying Cauchy–Schwarz. No estimate
on the joint density of the two planes is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale (space)
open Joint
open UniqueCFT UniqueCFT.GNS.Spectrum RealTime
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- The unprojected bounded insertion against arbitrary exterior L²
vectors, including its integrability before taking the expectation. -/
theorem matrix_bound {η : FieldLaw} {F : Radial.Ambient η} {U : Set (Point 2)}
    (hF : Capped (μ := η) F)
    (hb : ∀ᵐ ω ∂η.toMeasure, |(space η U).starProjection F ω| ≤ ε)
    {X Y : Bulk η} (hX : X ∈ record η U) (hY : Y ∈ record η U) :
    Integrable (fun ω => conj (X ω) * (F ω : ℂ) * Y ω) η.toMeasure ∧
      ‖∫ ω, conj (X ω) * (F ω : ℂ) * Y ω ∂η.toMeasure‖ ≤ ‖X‖ * (ε * ‖Y‖) := by
  constructor
  · apply (L2.integrable_inner (𝕜 := ℂ) X (multiplier hF Y)).congr
    filter_upwards [multiplier_ae hF Y] with ω hω
    rw [hω, RCLike.inner_apply]
    ring
  have hP : Capped (μ := η) ((space η U).starProjection F) := ⟨ε,hb⟩
  have he (u) (hu : u ∈ Radial.localSpace η U) :
      ⟪F,u⟫_ℝ = ⟪(space η U).starProjection F,u⟫_ℝ := by
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (show u ∈ space η U from hu)]
  rw [← multiplier_inner hF X Y, multiplier_exchange hF hP he hX hY]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (multiplier_norm hP hb Y) (norm_nonneg _))

/-- The two vectors may depend arbitrarily on the exterior, even if
their product is only in L¹. -/
theorem uniform_matrix (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x e f : Point 2), radius e = 1 → radius f = 1 →
      ∀ ρ : ℝ, d ≤ ρ → ∀ t : ℝ, 0 < t → t ≤ ρ →
      ∀ X Y : Bulk (Probe.law μ p), X ∈ record (Probe.law μ p) (exterior x ρ) →
        Y ∈ record (Probe.law μ p) (exterior x ρ) →
        Integrable (fun ω => conj (X ω) * (remainder D.data Δ C t x e f r ω : ℂ) * Y ω)
          (Probe.law μ p).toMeasure ∧
        ‖∫ ω, conj (X ω) * (remainder D.data Δ C t x e f r ω : ℂ) * Y ω
          ∂(Probe.law μ p).toMeasure‖ ≤ ‖X‖ * (ε * ‖Y‖) := by
  filter_upwards [self_mem_nhdsWithin, uniform_projection_error D hℓ hT hd hε]
    with r hr hb x e f he hf ρ hρ t ht hle X Y hX hY
  exact matrix_bound (remainder_capped D.coherent Δ C x e f ht hr)
    (hb x e f he hf ρ hρ t ht hle) hX hY

/-- A plane at time s can be read from the full exterior, even when
its time distance is exactly the prescribed gap. -/
theorem plane_exterior {η : FieldLaw} (hη : IsSubsequentialScalingLimit ν p a η)
    (x : Point 2) {s : ℝ} (hs : ρ ≤ |s - x 0|) (ξ : Wick.plane η) :
    Wick.sampleShift hη s ξ.val ∈ record η (exterior x ρ) := by
  rcases le_total s (x 0) with hl | hr
  · have hξ : ξ.val ∈ record η (below 0) :=
      Entropy.Kosaki.complex_lpMeas_le (Wick.plane_below_negative hη) ξ.property
    have hb := shift_below hη hξ s
    rw [zero_add] at hb
    refine record_mono ?_ hb
    intro q hq
    have hdist := dist_le_pi_dist q x 0
    rw [Real.dist_eq] at hdist
    rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hs
    change ρ < dist q x
    apply lt_of_lt_of_le _ hdist
    have hq' : q 0 < s := hq
    linarith only [hs, hq', neg_le_abs (q 0 - x 0)]
  · have hξ : ξ.val ∈ record η (above 0) :=
      Entropy.Kosaki.complex_lpMeas_le (Wick.plane_below hη) ξ.property
    have hb := shift_above hη hξ s
    rw [zero_add] at hb
    refine record_mono ?_ hb
    intro q hq
    have hdist := dist_le_pi_dist q x 0
    rw [Real.dist_eq] at hdist
    rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hs
    change ρ < dist q x
    apply lt_of_lt_of_le _ hdist
    have hq' : s < q 0 := hq
    linarith only [hs, hq', le_abs_self (q 0 - x 0)]

/-- A common scale works for arbitrary complex plane vectors at any
two times outside the gap. The center need not lie on the time-zero plane. -/
theorem uniform_plane (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x e f : Point 2), radius e = 1 → radius f = 1 →
      ∀ l u ρ : ℝ, d ≤ ρ → ρ ≤ |l - x 0| → ρ ≤ |u - x 0| →
      ∀ t : ℝ, 0 < t → t ≤ ρ → ∀ ξ η : Wick.plane (Probe.law μ p),
        Integrable (fun ω => conj (Wick.sampleShift (tangent h p ha) l ξ.val ω) *
          (remainder D.data Δ C t x e f r ω : ℂ) * Wick.sampleShift (tangent h p ha) u η.val ω)
          (Probe.law μ p).toMeasure ∧
        ‖∫ ω, conj (Wick.sampleShift (tangent h p ha) l ξ.val ω) *
          (remainder D.data Δ C t x e f r ω : ℂ) * Wick.sampleShift (tangent h p ha) u η.val ω
          ∂(Probe.law μ p).toMeasure‖ ≤ ‖ξ‖ * (ε * ‖η‖) := by
  filter_upwards [uniform_matrix D hℓ hT hd hε] with r hr x e f he hf l u ρ hρ hl hu t ht hle ξ η
  have hm := hr x e f he hf ρ hρ t ht hle _ _ (plane_exterior (tangent h p ha) x hl ξ)
    (plane_exterior (tangent h p ha) x hu η)
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map] at hm
  exact hm

end StressTensor.IsingIII.OPE.Buffered
end
