module

public import StressTensor.IsingIII.RealTime.Wave
import Mathlib.MeasureTheory.Integral.Prod

/-! Switching the point form and the spacetime integral. Absolute
summability follows from the independent fifth-order bounds at the
two ends. With positive heat gaps the integrand reduces pointwise to
the Euclidean compression transported by the real time evolution. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap

variable {R : WightmanFamily 2}

namespace PointMatrix

variable (P : PointMatrix R) (f : 𝓢(Point 2, ℂ)) {ξ η : GNS.space R}

def integrand (ξ η : GNS.space R) (p : ℕ × ℕ) (q : Place × ℝ) :=
  f (join q.2 q.1) * P.term ξ η p q

theorem integrand_mem (ξ η : GNS.space R) (p : ℕ × ℕ) :
    Integrable (P.integrand f ξ η p) (volume.prod volume) :=
  Oscillation.matrix_integrable (evolution R) p.1 p.2 (fun y => P.block y p.1 p.2)
    (P.continuous p.1 p.2) (fun y => P.bound y p.1 p.2) f ξ η

theorem integrand_sum (hx : Smooth R ξ) (hy : Smooth R η) :
    Summable (fun p => ∫ q, ‖P.integrand f ξ η p q‖ ∂(volume.prod volume)) := by
  let F (q : Place × ℝ) := Oscillation.majorant 0 f q.1 q.2
  have hi : Integrable F (volume.prod volume) := Oscillation.integrable_majorant_prod 0 f
  refine ((P.envelope_summable hx hy).mul_left (∫ q, F q ∂(volume.prod volume))).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  intro p
  rw [← integral_mul_const]
  refine integral_mono (P.integrand_mem f ξ η p).norm (hi.mul_const _) ?_
  intro q
  change ‖P.integrand f ξ η p q‖ ≤ F q * P.envelope ξ η p
  rw [integrand, norm_mul]
  exact mul_le_mul (Oscillation.slice_value 0 f q.1 q.2) (P.term_bound ξ η p q)
    (norm_nonneg _) (Oscillation.majorant_nonneg _ _ _ _)

theorem wave_integrable (hx : Smooth R ξ) (hy : Smooth R η) :
    Integrable (fun q : Place × ℝ => f (join q.2 q.1) * P.wave ξ η q)
      (volume.prod volume) := by
  have hj := Diamond.Domain.Magnetic.Plane.continuous_join.comp
    (continuous_snd.prodMk continuous_fst)
  have hc := (f.continuous.comp hj).mul (P.wave_continuous hx hy)
  refine ((Oscillation.integrable_majorant_prod 0 f).mul_const
    (∑' p, P.envelope ξ η p)).mono' hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun q => ?_
  rw [norm_mul]
  exact mul_le_mul (Oscillation.slice_value 0 f q.1 q.2) (P.wave_bound hx hy q)
    (norm_nonneg _) (Oscillation.majorant_nonneg _ _ _ _)

theorem field_prod (hx : Smooth R ξ) (hy : Smooth R η) :
    ⟪ξ, P.field f η⟫_ℂ =
      ∫ q : Place × ℝ, f (join q.2 q.1) * P.wave ξ η q ∂(volume.prod volume) := by
  have hs := (P.controlled f).matrix_summable (spectrum R) ξ hy
  have he (p : ℕ × ℕ) :
      ⟪ξ, P.smear f p.1 p.2 η⟫_ℂ = ∫ q, P.integrand f ξ η p q ∂(volume.prod volume) := by
    rw [P.smear_inner, integral_prod _ (P.integrand_mem f ξ η p)]
    rfl
  rw [P.field_inner f ξ hy]
  refine Eq.trans hs.tsum_prod.symm ?_
  refine (tsum_congr he).trans ?_
  rw [integral_tsum_of_summable_integral_norm (P.integrand_mem f ξ η) (P.integrand_sum f hx hy)]
  simp only [integrand, wave, tsum_mul_left]

theorem field_integral (hx : Smooth R ξ) (hy : Smooth R η) :
    ⟪ξ, P.field f η⟫_ℂ = ∫ y, ∫ t, f (join t y) * P.wave ξ η (y,t) := by
  rw [P.field_prod f hx hy, integral_prod _ (P.wave_integrable f hx hy)]

theorem field_spacetime (hx : Smooth R ξ) (hy : Smooth R η) :
    ⟪ξ, P.field f η⟫_ℂ = ∫ q, f q * P.wave ξ η (foot q, q 0) := by
  rw [P.field_prod f hx hy, ← Oscillation.pack_volume.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun ⟨y,t⟩ => ?_
  simp only [Oscillation.pack_apply, foot_join, join_zero]

theorem field_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (A : Place → GNS.space R →L[ℂ] GNS.space R) (he : P.Compression s t A)
    (ξ η : GNS.space R) :
    ⟪(timeHeat R).T s ξ, P.field f ((timeHeat R).T t η)⟫_ℂ =
      ∫ y, ∫ u, f (join u y) *
        ⟪(evolution R).U (-u) ξ, A y ((evolution R).U (-u) η)⟫_ℂ := by
  have hx : Smooth R ((timeHeat R).T s ξ) := smooth_heat (spectrum R) hs ξ
  have hy : Smooth R ((timeHeat R).T t η) := smooth_heat (spectrum R) ht η
  rw [P.field_integral f hx hy]
  simp_rw [P.wave_heat hs ht A he]

end PointMatrix

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ}
    {p : NormalizationTest} {ha : IsVanishingMesh a}

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (i j : Fin 3)
    (f : 𝓢(Point 2, ℂ)) {ξ η : GNS.space R}

theorem stress_integral (hx : Smooth R ξ) (hy : Smooth R η) :
    ⟪ξ, D.stress M i j f η⟫_ℂ =
      ∫ q, f q * D.point M (foot q) i j ((evolution R).U (-(q 0)) ξ)
        ((evolution R).U (-(q 0)) η) := by
  rw [stress, (D.matrix M i j).field_spacetime f hx hy]
  simp_rw [D.wave_point]

theorem stress_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T s ξ, D.stress M i j f ((timeHeat R).T t η)⟫_ℂ =
      ∫ y, ∫ u, f (join u y) *
        ⟪(evolution R).U (-u) ξ, D.gap M y i j hs ht ((evolution R).U (-u) η)⟫_ℂ :=
  (D.matrix M i j).field_heat f hs ht _ (D.compression M i j hs ht) ξ η

end Source
end StressTensor.IsingIII.RealTime
end
