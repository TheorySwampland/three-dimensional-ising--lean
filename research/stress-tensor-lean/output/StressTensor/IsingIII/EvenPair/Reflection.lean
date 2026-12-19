module

public import StressTensor.IsingIII.EvenPair.Mode
public import StressTensor.IsingIII.RealTime.Reflection

/-! Reflection formula for a positive-time wave. The two translated
bulk readings occupy opposite half-spaces before conditioning. -/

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
open UniqueCFT.Coupling RealTime

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hs : IsScaleCovariant (Probe.law μ p) Δ)

theorem wave_identification (t : ℝ) (W : Bulk (Probe.law μ p)) :
    M.identification hμ (wave M hμ t W) =
      (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto (Wick.sampleShift hμ (-t) W) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨x, rfl⟩ := (M.identification hμ).surjective y
  rw [LinearIsometryEquiv.inner_map_map, wave_inner,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← (Wick.sampleShift hμ (-t)).inner_map_map (M.receiveIso hμ t x), shift_receive,
    neg_add_cancel, M.receiveIso_apply, RealTime.shift_zero]

section

variable {η : FieldLaw} (hη : IsSubsequentialScalingLimit ν p a η)

theorem shift_real (t : ℝ) (A : Ambient η) :
    Wick.sampleShift hη t (complexVector A) =
      complexVector (shiftLp hη (t • Diamond.time) A) := by
  rw [Wick.physical_time_vec]
  exact complexVector_comp (shift_preserving hη _) A

theorem reflect_real (A : Ambient η) :
    Wick.reflectLp hη A = reflectLp hη (UniqueCFT.Radial.axis 0) A := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving A (Wick.timeMirror.preserving hη)).trans ?_
  refine EventuallyEq.trans ?_ (reflectLp_ae hη _ A).symm
  exact Eventually.of_forall fun ω => congrArg A (time_sample ω).symm

end

theorem realWave_identification (t : ℝ) (A : Ambient (Probe.law μ p)) :
    M.identification hμ (realWave M hμ t A) =
      (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto
        (complexVector (shiftLp hμ ((-t) • Diamond.time) A)) := by
  rw [← shift_real]
  exact wave_identification M hμ _ _

theorem realWave_inner {t : ℝ} {A B : Ambient (Probe.law μ p)}
    (ha : A ∈ localSpace (Probe.law μ p) (below t))
    (hb : B ∈ localSpace (Probe.law μ p) (below t)) :
    ⟪realWave M hμ t A, realWave M hμ t B⟫_ℂ =
      (⟪shiftLp hμ ((-t) • Diamond.time) A,
        reflectLp hμ (UniqueCFT.Radial.axis 0) (shiftLp hμ ((-t) • Diamond.time) B)⟫_ℝ : ℂ) := by
  have hn {U : Ambient (Probe.law μ p)} (hU : U ∈ localSpace (Probe.law μ p) (below t)) :
      shiftLp hμ ((-t) • Diamond.time) U ∈ localSpace (Probe.law μ p) Wick.negativeTime := by
    refine localSpace_mono _ ?_ (shiftLp_local hμ _ hU)
    rintro _ ⟨x,hx,rfl⟩
    change x 0 < t at hx
    change (x + (-t) • Diamond.time) 0 < 0
    rw [Pi.add_apply, Pi.smul_apply, Diamond.time_zero, smul_eq_mul, mul_one, ← sub_eq_add_neg]
    exact sub_neg.mpr hx
  have hre : reverse hμ (complexVector (shiftLp hμ ((-t) • Diamond.time) B)) =
      complexVector (Wick.reflectLp hμ (shiftLp hμ ((-t) • Diamond.time) B)) :=
    complexVector_comp (Wick.timeMirror.preserving hμ) _
  rw [← (M.identification hμ).inner_map_map, realWave_identification, realWave_identification,
    ← project_reverse hμ M.reconstruction (complexVector (shiftLp hμ ((-t) • Diamond.time) B)),
    hre, ← separate_zero hμ (complexVector_mem (hn ha))
      (complexVector_mem (Wick.reflectLp_neg hμ (hn hb))),
    complexVector_inner, reflect_real]

#check @wave_identification
#print axioms wave_identification
#check @shift_real
#print axioms shift_real
#check @reflect_real
#print axioms reflect_real
#check @realWave_identification
#print axioms realWave_identification
#check @realWave_inner
#print axioms realWave_inner

end StressTensor.IsingIII.EvenPair
end
