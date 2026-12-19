module

public import StressTensor.IsingIII.RealTime.Chain.Trace.Layer
import Mathlib.Tactic.Ring

/-! Complex external records and vector-valued spatial integrals.
A bounded factor is used first in products of two L² vectors. Density
removes this extra bound when comparing the resulting vector pairings. -/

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
open UniqueCFT.Entropy.Kosaki
open scoped ENNReal

variable {η : FieldLaw} {U : Set (Point 2)} {X Y : Bulk η}

theorem test_record {V W : Bulk η}
    (he : ∀ Z ∈ record η U, (∃ B : ℝ, ∀ᵐ ω ∂η.toMeasure, ‖Z ω‖ ≤ B) →
      ⟪Z, V⟫_ℂ = ⟪Z, W⟫_ℂ) (hx : X ∈ record η U) :
    ⟪X, V⟫_ℂ = ⟪X, W⟫_ℂ := by
  have hm := Coupling.localField_le U
  have hc : IsClosed {Z : Bulk η | ⟪Z, V⟫_ℂ = ⟪Z, W⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  refine Lp.induction_stronglyMeasurable hm (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun Z : Bulk η => ⟪Z, V⟫_ℂ = ⟪Z, W⟫_ℂ) ?_ ?_ (hc.preimage continuous_subtypeVal)
    X (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
  · intro c s hs hs'
    let w := indicatorConstLp 2 (hm s hs) hs'.ne c
    change ⟪w, V⟫_ℂ = ⟪w, W⟫_ℂ
    refine he w (mem_lpMeas_indicatorConstLp hm hs _) ⟨‖c‖, ?_⟩
    have hw : w =ᵐ[η.toMeasure] s.indicator (fun _ => c) := indicatorConstLp_coeFn
    filter_upwards [hw] with ω hω
    rw [hω]
    by_cases h : ω ∈ s <;> simp [h]
  intro u v h₁ h₂ _ _ _ hu hv
  rw [inner_add_left, inner_add_left, hu, hv]

theorem external_product (hx : X ∈ record η U) (hy : Y ∈ record η U)
    (hb : ∃ B : ℝ, ∀ᵐ ω ∂η.toMeasure, ‖X ω‖ ≤ B) :
    ∃ Z ∈ record η U, Z =ᵐ[η.toMeasure] fun ω => X ω * conj (Y ω) := by
  obtain ⟨B, hb⟩ := hb
  have hX := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  have hY := mem_lpMeas_iff_aestronglyMeasurable.mp hy
  have hm := hX.mul (Complex.continuous_conj.comp_aestronglyMeasurable hY)
  have hp : MemLp (fun ω => X ω * conj (Y ω)) 2 η.toMeasure := by
    refine (Lp.memLp Y).of_le_mul (c := B) (hm.mono (Coupling.localField_le U)) ?_
    filter_upwards [hb] with ω hω
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  exact ⟨hp.toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr (hm.congr hp.coeFn_toLp.symm),
    hp.coeFn_toLp⟩

theorem external_inner {V Z : Bulk η} {v : Ambient η}
    (hz : Z =ᵐ[η.toMeasure] fun ω => X ω * conj (Y ω))
    (hv : V =ᵐ[η.toMeasure] fun ω => (v ω : ℂ) * Y ω) :
    ⟪Z, complexVector v⟫_ℂ = ⟪X, V⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz, hv, Complex.ofRealCLM.coeFn_compLp v] with ω h₁ h₂ h₃
  simp only [complexVector, h₁, h₂, h₃, Complex.ofRealCLM_apply, RCLike.inner_apply, map_mul,
    starRingEnd_apply, star_star]
  ring

variable {f : RealTest}

theorem slice_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ) {V : Place → E} (hc : Continuous V) :
    Integrable (fun y : Place => (f (join s y) : ℂ) • V y) := by
  have hu := section_mem hf s
  have hg : Continuous fun y : Place => (f (join s y) : ℂ) :=
    Complex.continuous_ofReal.comp hu.1.continuous
  have hk : HasCompactSupport fun y : Place => (f (join s y) : ℂ) :=
    hu.2.comp_left Complex.ofReal_zero
  exact (hg.smul hc).integrable_of_hasCompactSupport (hk.smul_right (f' := V))

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {ρ : ℝ}
    {F : Reading Coupling.globalGerm (Probe.law μ p).toMeasure}
    {Z : Bulk (Probe.law μ p)}

include ha in
theorem trace_complex (Q : Plane.Trace F) (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ)
    (hρ : 0 < ρ) (hZ : Z ∈ record (Probe.law μ p) (outside (2*ρ))) :
    (Joint.probeScale μ p : ℂ) * ⟪Z, complexVector (F.value f s)⟫_ℂ =
      ∫ y : Place, (f (join s y) : ℂ) *
        ⟪Z, complexVector (Probe.representative h p (join 0 y) ρ)⟫_ℂ := by
  let V (y : Place) := complexVector (Probe.representative h p (join 0 y) ρ)
  have hj : Continuous (join 0) := continuous_join.comp (continuous_const.prodMk continuous_id)
  have hv : Continuous V :=
    (Complex.ofRealCLM.compLpL 2 (Probe.law μ p).toMeasure).continuous.comp
      ((magnetic_shell_continuous h p ha hρ).comp hj)
  let W := ∫ y : Place, (f (join s y) : ℂ) • V y
  have hw (U : Bulk (Probe.law μ p)) :
      ⟪U, W⟫_ℂ = ∫ y : Place, (f (join s y) : ℂ) * ⟪U, V y⟫_ℂ := by
    unfold W
    rw [← integral_inner (slice_integrable hf s hv)]
    simp only [inner_smul_right]
  have hreal (u : Ambient (Probe.law μ p))
      (hu : u ∈ localSpace (Probe.law μ p) (outside (2*ρ))) :
      (Joint.probeScale μ p : ℂ) * ⟪complexVector u, complexVector (F.value f s)⟫_ℂ =
        ⟪complexVector u, W⟫_ℂ := by
    rw [complexVector_inner, trace_real h p ha Q hf s hρ hu, ← integral_complex_ofReal,
      ← integral_const_mul, hw]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [V, complexVector_inner, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [mul_left_comm, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr
      (Probe.probeScale_pos h p).ne')]
  refine Eq.trans ?_ (hw Z)
  rw [← complexVector_parts Z, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
    mul_add, mul_left_comm _ (conj Complex.I), hreal _ (realPart_mem hZ), hreal _ (imagPart_mem hZ)]

end StressTensor.IsingIII.RealTime.Chain
end
