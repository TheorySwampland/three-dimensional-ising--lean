module

public import StressTensor.IsingIII.EvenPair.Decay.Main
import StressTensor.IsingIII.RealTime.Chain.Product

/-! Constants survive the heat pairing. Every single-end contribution on
a positive radial level has zero vacuum coefficient. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open RadialSpin.Odd (insertAt)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hs : IsScaleCovariant (Probe.law μ p) Δ)

theorem realWave_norm_le (t : ℝ) (A : Ambient (Probe.law μ p)) :
    ‖realWave M hμ t A‖ ≤ ‖A‖ := by
  refine (wave_norm_le M hμ t (complexVector A)).trans_eq ?_
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), complexVector_inner, real_inner_self_eq_norm_sq]
  exact Real.sqrt_sq (norm_nonneg _)

theorem complex_vacuum (η : FieldLaw) : complexVector (vacuum η).val =
    (Entropy.Planar.vacuum Coupling.globalGerm η.toMeasure).val := by
  apply Lp.ext
  refine (Complex.ofRealCLM.coeFn_compLp' (vacuum η).val).trans ?_
  filter_upwards [Lp.coeFn_const 2 η.toMeasure (1 : ℝ),
    Entropy.Planar.vacuum_ae Coupling.globalGerm η.toMeasure] with ω hr hc
  change (((Lp.const 2 η.toMeasure (1 : ℝ)) ω : ℝ) : ℂ) = _
  rw [hr, hc, Function.const_apply, Complex.ofReal_one]

theorem realWave_vacuum {t : ℝ} (ht : 0 ≤ t) :
    realWave M hμ t (vacuum (Probe.law μ p)).val = GNS.vacuum R := by
  change wave M hμ t (complexVector (vacuum (Probe.law μ p)).val) = _
  rw [complex_vacuum, wave_vacuum M hμ ht]

theorem realWave_mean (t : ℝ) (A : Ambient (Probe.law μ p)) :
    ⟪GNS.vacuum R,realWave M hμ t A⟫_ℂ =
      Complex.ofReal (∫ ω, A ω ∂(Probe.law μ p).toMeasure) := by
  have hv : M.receiveIso hμ t (GNS.vacuum R) =
      complexVector (vacuum (Probe.law μ p)).val := by
    rw [complex_vacuum]
    exact Lp.ext ((RealTime.Chain.receive_vacuum M hμ t).trans
      (Entropy.Planar.vacuum_ae _ _).symm)
  change ⟪GNS.vacuum R,wave M hμ t (complexVector A)⟫_ℂ = _
  rw [wave_inner, hv, complexVector_inner, real_inner_comm, Signed.integral_vector]
  rfl

theorem singleWave_centered (hΔ : 0 < Δ) (X : Plane.Place) (b : level hs (2*Δ)) (t : ℝ) :
    ⟪GNS.vacuum R,singleWave M hμ hs X b t⟫_ℂ = 0 := by
  change ⟪GNS.vacuum R,realWave M hμ t (leg hμ hs (2*Δ) b.val X (t/4))⟫_ℂ = 0
  rw [realWave_mean, Signed.integral_vector, leg, insertAt, real_inner_smul_left,
    ← Signed.integral_vector, Decay.placed_mean, Decay.level_mean hs (mul_pos zero_lt_two hΔ)
      b.property, mul_zero, Complex.ofReal_zero]

theorem complexSingle_centered (hΔ : 0 < Δ) (X : Plane.Place)
    (b : level hs (2*Δ) × level hs (2*Δ)) (t : ℝ) :
    ⟪GNS.vacuum R,complexSingle M hμ hs X b t⟫_ℂ = 0 := by
  rw [Decay.complex_eq, Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right,
    singleWave_centered M hμ hs hΔ, singleWave_centered M hμ hs hΔ, mul_zero, add_zero]

#check @realWave_norm_le
#print axioms realWave_norm_le
#check @complex_vacuum
#print axioms complex_vacuum
#check @realWave_vacuum
#print axioms realWave_vacuum
#check @realWave_mean
#print axioms realWave_mean
#check @singleWave_centered
#print axioms singleWave_centered
#check @complexSingle_centered
#print axioms complexSingle_centered

end StressTensor.IsingIII.EvenPair
end
