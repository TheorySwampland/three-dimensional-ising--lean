module

public import StressTensor.IsingIII.RealTime.Chain.Heat
public import UniqueCFT.Conformal.Domain.TraceActual
public import UniqueCFT.Conformal.Domain.PlaneBoundaryProfile
import StressTensor.Color.Dominated

/-! Reading a compact time section of the original magnetic field
between two exterior records. The strong trace layer and the family
of bounded point representatives give the same spatial integral. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Profile Reading sectionAt section_mem
  continuous_join join_shift)
open UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology

variable {K : Point 2 → ℝ} {f : RealTest} {s : ℝ}

theorem slice_continuous (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hK : Continuous K) (s : ℝ) :
    Continuous fun t => ∫ y : Place, f (join s y) * K (join t y) := by
  let G (t : ℝ) (y : Place) := f (join s y) * K (join t y)
  have hu := section_mem hf s
  have hi : IsCompact (tsupport (sectionAt s f)) := hu.2
  have hc : Continuous (Function.uncurry G) :=
    (hu.1.continuous.comp continuous_snd).mul (hK.comp continuous_join)
  refine (continuous_parametric_integral_of_continuous (μ := volume) hc hi).congr ?_
  intro t
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have h₀ : f (join s y) = 0 := not_ne_iff.mp fun hn => hy (subset_tsupport _ hn)
  exact mul_eq_zero_of_left h₀ _

theorem layer_integral (P : Profile) (n : ℕ) {g : RealTest}
    (hg : ∀ q, g q = P.ρ n (q 0) * f (q + (s - q 0) • Diamond.time))
    (hi : Integrable (fun q => g q * K q)) :
    (∫ q, g q * K q) = ∫ t, P.ρ n t * ∫ y : Place, f (join s y) * K (join t y) := by
  let F (q : Point 2) := g q * K q
  have hm := (volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0).symm
  have hp := hm.integrable_comp_of_integrable hi
  refine (hm.integral_comp' F).symm.trans ((integral_prod _ hp).trans ?_)
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change g (join t y) * K (join t y) = _
  rw [hg, join_shift, foot_join, join_zero, mul_assoc]

theorem layer_limit (P : Profile) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hK : Continuous K) {g : ℕ → RealTest}
    (hg : ∀ n q, g n q = P.ρ n (q 0) * f (q + (s - q 0) • Diamond.time))
    (hi : ∀ᶠ n in atTop, Integrable (fun q => g n q * K q)) :
    Tendsto (fun n => ∫ q, g n q * K q) atTop (𝓝 (∫ y : Place, f (join s y) * K (join 0 y))) := by
  let G := fun t => ∫ y : Place, f (join s y) * K (join t y)
  have hc : Continuous (fun t => (G t : ℂ)) :=
    Complex.continuous_ofReal.comp (slice_continuous hf hK s)
  have ht := P.scalar_limit (G := fun t => (G t : ℂ))
    (Eventually.of_forall fun _ => hc.continuousAt)
  refine ((Complex.continuous_re.tendsto _).comp ht).congr' ?_
  filter_upwards [hi] with n hn
  rw [Function.comp_apply, layer_integral P n (hg n) hn]
  simp only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]
  rfl

/-- The exterior may include both sides of the sharp plane. -/
def outside (ρ : ℝ) : Set (Point 2) := below (-ρ) ∪ above ρ

theorem outside_subset {ρ : ℝ} (q : Point 2) (hq : q 0 ∈ Set.Ioo 0 ρ) :
    outside (2*ρ) ⊆ Joint.exterior q ρ := by
  intro x hx
  have hd := dist_le_pi_dist x q 0
  rw [Real.dist_eq] at hd
  change ρ < dist x q
  rcases hx with hx | hx
  · exact lt_of_lt_of_le (show ρ < -(x 0 - q 0) by
      linarith only [hq.1, hq.2, show x 0 < -(2*ρ) from hx]) ((neg_le_abs _).trans hd)
  exact lt_of_lt_of_le (show ρ < x 0 - q 0 by
    linarith only [hq.2, show 2*ρ < x 0 from hx]) ((le_abs_self _).trans hd)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {ρ : ℝ}
    {F : Reading Coupling.globalGerm (Probe.law μ p).toMeasure}
    {Z : Ambient (Probe.law μ p)}

include ha in
theorem trace_real (Q : Plane.Trace F) (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ)
    (hρ : 0 < ρ) (hZ : Z ∈ localSpace (Probe.law μ p) (outside (2*ρ))) :
    ⟪Z, F.value f s⟫_ℝ = ∫ y : Place, f (join s y) *
      ((Joint.probeScale μ p)⁻¹ * ⟪Z, Probe.representative h p (join 0 y) ρ⟫_ℝ) := by
  obtain ⟨g, hc, hg, ξ, hξ, ht⟩ := Q.approx f hf s
  have hη := tangent h p ha
  let L (q : Point 2) := (Joint.probeScale μ p)⁻¹ * ⟪Z, Probe.representative h p q ρ⟫_ℝ
  have hl : Continuous L := continuous_const.mul
    (continuous_const.inner (magnetic_shell_continuous h p ha hρ))
  have he : ∀ᶠ n in atTop, Integrable (fun q => g n q * L q) ∧
      ⟪Z, ξ n⟫_ℝ = ∫ q, g n q * L q := by
    filter_upwards [Diamond.Domain.HeatField.scale_tendsto.eventually_le_const hρ] with n hn
    have hv : ξ n = Plane.vector hη (g n) :=
      Lp.ext ((hξ n).trans (Plane.vector_ae hη (g n)).symm)
    rw [hv]
    exact Color.magnetic_integral hη h (Probe.full h p) (Probe.scale h p)
      (Probe.representative_family h p) hρ (hc n)
      (fun q hq => localSpace_mono _ (outside_subset q
        (Q.profile.support_layer_in_gap (hg n) hn q hq)) hZ)
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inner (𝕜 := ℝ) ht)
    (layer_limit Q.profile hf hl hg (he.mono fun _ hn => hn.1)) (he.mono fun _ hn => hn.2)

end StressTensor.IsingIII.RealTime.Chain
end
