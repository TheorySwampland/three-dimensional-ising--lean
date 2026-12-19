module

public import StressTensor.IsingIII.RealTime.Detection
public import StressTensor.IsingIII.RealTime.Tensor
import StressTensor.Probe.Detection.Main
import Mathlib.MeasureTheory.Integral.Prod

/-! # Compact detection of a nonzero damped tensor component -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum RealTime
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero foot foot_join join_foot)
open scoped InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

/-- The real part of the translation coefficient at zero is the norm
squared. A compact real test therefore detects the spacetime integral. -/
private theorem coefficient_ne {ξ : GNS.space R} (hn : ξ ≠ 0) :
    ∃ ρ : RealTest, HasCompactSupport (ρ : Point 2 → ℝ) ∧
      (∫ y : Place, ∫ t : ℝ, Oscillation.complexify ρ (join t y) *
        ⟪ξ, (evolution R).U t (GNS.translation R (join 0 y) ξ)⟫_ℂ) ≠ 0 := by
  let k : Point 2 → ℂ := fun q => ⟪ξ, GNS.translation R q ξ⟫_ℂ
  have hc : Continuous k := continuous_const.inner (GNS.continuous_translation R ξ)
  have h₀ : (k 0).re ≠ 0 := by
    unfold k
    rw [GNS.translation_zero, one_apply_eq_self,
      show (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) ξ]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hn)
  obtain ⟨ρ, hρ, _, _, _, hsum⟩ :=
    Probe.average_ne (Complex.continuous_re.comp hc) h₀ one_pos
  refine ⟨ρ, hρ, ?_⟩
  let F : Point 2 → ℂ := fun q => (ρ q : ℂ) * k q
  have hco : HasCompactSupport (fun q => (ρ q : ℂ)) :=
    hρ.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hi : Integrable F volume :=
    ((Complex.continuous_ofReal.comp ρ.continuous).mul hc).integrable_of_hasCompactSupport
      (hco.mul_right (f' := k))
  have hF : (∫ q, F q) ≠ 0 := by
    intro hz
    apply hsum
    have hre := integral_re hi
    rw [hz] at hre
    simpa only [F, Function.comp_apply, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using hre
  have hp := Oscillation.pack_volume.integrable_comp_of_integrable hi
  apply ne_of_eq_of_ne _ hF
  refine Eq.symm ((Oscillation.pack_volume.integral_comp' F).symm.trans
    ((integral_prod _ hp).trans ?_))
  refine integral_congr_ae (Eventually.of_forall fun y =>
    integral_congr_ae (Eventually.of_forall fun t => ?_))
  simp only [Function.comp_apply, Oscillation.pack_apply, F, k, Oscillation.complexify_apply]
  rw [PointMatrix.split_translation R (join t y), foot_join, join_zero]

/-- Place the detecting scalar test in one tensor coordinate. All other
coordinates vanish identically, so no cancellation is possible. -/
theorem tensor_vacuum_ne (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)
    (hb : ∃ i j, RealTime.bT D M i j ≠ 0) :
    ∃ f : RealTime.Window, (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) ∧
      D.tensorField M f (GNS.vacuum R) ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hb
  obtain ⟨ρ, hρ, hpair⟩ := coefficient_ne hij
  let f : RealTime.Window := fun k => if k = (i,j) then ρ else 0
  refine ⟨f, ?_, ?_⟩
  · intro k
    unfold f
    split
    · exact hρ
    exact HasCompactSupport.zero
  have hv : Smooth R (GNS.vacuum R) := GNS.vector_smooth R Diamond.time []
  rw [D.tensor_apply M f hv, Finset.sum_eq_single (i,j)]
  · change D.stress M i j (Oscillation.complexify (f (i,j))) (GNS.vacuum R) ≠ 0
    rw [show f (i,j) = ρ by simp [f]]
    intro hz
    apply hpair
    rw [← bT_window D M i j, hz, map_zero, inner_zero_right]
  · intro k _ hk
    change D.stress M k.1 k.2 (Oscillation.complexify (f k)) (GNS.vacuum R) = 0
    rw [show f k = 0 from ite_eq_right hk, map_zero]
    exact (D.matrix M k.1 k.2).test_zero hv
  simp

end StressTensor.IsingIII.FieldIdentity
