module

public import StressTensor.IsingIII.OPE.Buffered.Plane
import Mathlib.Tactic.Ring

/-! Operator norm convergence on the original magnetic Hilbert space.
Both heat gaps may vary above the same positive threshold. -/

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
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

variable (M : RealTime.Unit.Model μ R p) {r s t : ℝ}

private theorem segment_difference
    {F G K : Radial.Ambient (Probe.law μ p)}
    (hη : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (hf : Capped (μ := Probe.law μ p) F) (hg : Capped (μ := Probe.law μ p) G)
    (hk : Capped (μ := Probe.law μ p) K) (b c : ℝ)
    (he : ∀ᵐ ω ∂(Probe.law μ p).toMeasure, K ω = b * F ω - c * G ω) (l u : ℝ) :
    RealTime.segment M hη hk l u =
      b • RealTime.segment M hη hf l u - c • RealTime.segment M hη hg l u := by
  have hm (v : Bulk (Probe.law μ p)) :
      multiplier hk v = (b : ℂ) • multiplier hf v - (c : ℂ) • multiplier hg v := by
    apply Lp.ext
    filter_upwards [he, multiplier_ae hk v, multiplier_ae hf v, multiplier_ae hg v,
      Lp.coeFn_sub ((b : ℂ) • multiplier hf v) ((c : ℂ) • multiplier hg v),
      Lp.coeFn_smul (b : ℂ) (multiplier hf v), Lp.coeFn_smul (c : ℂ) (multiplier hg v)]
      with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₂, h₁, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, sub_mul,
      h₅, Pi.sub_apply, h₆, h₇, Pi.smul_apply, Pi.smul_apply, h₃, h₄, smul_eq_mul, smul_eq_mul,
      mul_assoc, mul_assoc]
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [RealTime.segment, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply]
  rw [hm, map_sub, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]

/-- Normalized magnetic pair compressed between planes at -s and t.
Only its values at positive r enter the right limit. -/
def dampedPair (y : Place) (e : Point 2) (s t r : ℝ) : GNS.space R →L[ℂ] GNS.space R :=
  if hr : 0 < r then
    RealTime.segment M (tangent h p ha) (pair_capped D.coherent Δ (join 0 y) e hr) (-s) t
  else 0

theorem dampedPair_integral (y : Place) (e : Point 2) (s t : ℝ) (hr : 0 < r)
    (ξ η : GNS.space R) :
    ⟪ξ, dampedPair D M y e s t r η⟫_ℂ =
      ∫ ω, conj (M.receiveIso (tangent h p ha) (-s) ξ ω) *
        (magneticPair D.data Δ (join 0 y) e r ω : ℂ) *
        M.receiveIso (tangent h p ha) t η ω ∂(Probe.law μ p).toMeasure := by
  rw [dampedPair, dite_eq_left hr, segment_integral]

theorem quotient_segment (y : Place) (e f : Point 2) (s t : ℝ) (hr : 0 < r) :
    RealTime.segment M (tangent h p ha) (quotient_capped D.coherent Δ (join 0 y) e f hr) (-s) t =
      (r ^ 3)⁻¹ • (dampedPair D M y e s t r - dampedPair D M y f s t r) := by
  rw [dampedPair, dampedPair, dite_eq_left hr, dite_eq_left hr, smul_sub]
  refine segment_difference M _ _ _ _ _ _ ?_ _ _
  filter_upwards [quotient_ae D.data Δ (join 0 y) e f r] with ω hω
  rw [hω, ← inv_mul_eq_div, mul_sub]

theorem remainder_segment (y : Place) (e f : Point 2) (C : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) :
    RealTime.segment M (tangent h p ha)
        (remainder_capped D.coherent Δ C (join 0 y) e f (lt_min hs ht) hr) (-s) t =
      (r ^ 3)⁻¹ • (dampedPair D M y e s t r - dampedPair D M y f s t r) -
        (-(3 * Δ) / (8 * Real.pi * C)) • D.bare M y (Primary.shear e f) hs ht := by
  rw [← quotient_segment D M y e f s t hr, Source.bare]
  have he := segment_difference M (tangent h p ha)
    (quotient_capped D.coherent Δ (join 0 y) e f hr)
    (D.capped (join 0 y) (Primary.shear e f) (lt_min hs ht))
    (remainder_capped D.coherent Δ C (join 0 y) e f (lt_min hs ht) hr)
    1 (-(3 * Δ) / (8 * Real.pi * C))
    (by
      filter_upwards [remainder_ae D.data Δ C (min s t) (join 0 y) e f r] with ω hω
      rw [one_mul]
      exact hω)
    (-s) t
  rwa [one_smul] at he

/-- The scale is uniform in the two heat gaps, magnetic identifications,
spatial centers and directions. It applies to the very same stress
operator used in the positive-time construction. -/
theorem uniform_damped (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (M : RealTime.Unit.Model μ R p) (y : Place) (e f : Point 2),
      radius e = 1 → radius f = 1 → ∀ (s t : ℝ) (hs : d ≤ s) (ht : d ≤ t),
        ‖(r ^ 3)⁻¹ • (dampedPair D M y e s t r - dampedPair D M y f s t r) -
          (-(3 * Δ) / (8 * Real.pi * C)) • D.bare M y (Primary.shear e f)
            (hd.trans_le hs) (hd.trans_le ht)‖ < ε := by
  filter_upwards [self_mem_nhdsWithin, uniform_plane D hℓ hT hd (half_pos hε)]
    with r hr hb M' y e f he hf s t hs ht
  rw [← remainder_segment D M' y e f C (hd.trans_le hs) (hd.trans_le ht) hr]
  refine lt_of_le_of_lt (opNorm_of_matrix (half_pos hε).le ?_) (half_lt_self hε)
  intro ξ η
  let I := M'.identification (tangent h p ha)
  have hst := le_min hs ht
  have hL : min s t ≤ |-s - join 0 y 0| := by
    rw [join_zero, sub_zero, abs_neg, abs_of_pos (hd.trans_le hs)]
    exact min_le_left _ _
  have hR : min s t ≤ |t - join 0 y 0| := by
    rw [join_zero, sub_zero, abs_of_pos (hd.trans_le ht)]
    exact min_le_right _ _
  have hi := (hb (join 0 y) e f he hf (-s) t _ hst hL hR _ (hd.trans_le hst) le_rfl
    (I ξ) (I η)).2
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at hi
  rw [segment_integral]
  exact hi

theorem tendsto_damped (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (y : Place) (e f : Point 2)
    (he : radius e = 1) (hf : radius f = 1) (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun r : ℝ => (r ^ 3)⁻¹ • (dampedPair D M y e s t r - dampedPair D M y f s t r))
      (𝓝[>] 0) (𝓝 ((-(3 * Δ) / (8 * Real.pi * C)) • D.bare M y (Primary.shear e f) hs ht)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform_damped D hℓ hT (lt_min hs ht) hε] with r hr
  rw [dist_eq_norm]
  exact hr M y e f he hf s t (min_le_left _ _) (min_le_right _ _)

end StressTensor.IsingIII.OPE.Buffered
end
