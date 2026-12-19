module

public import StressTensor.Joint.Probe.Basic
public import UniqueCFT.Conformal.Spectrum.Actual
import UniqueCFT.Field.Spectrum.Reflection
import UniqueCFT.Field.ReflectionBump

/-! The two ordered words may approach their insertion points at unrelated
rates. Their Gram entry is controlled by a single support radius, uniformly
in all of the unit-mass profiles. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt FieldMirror coordinateFieldMirror coordinateFieldMirror_reflect_isometry)
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- Otherwise a choice of bad profiles at each positive radius would
contradict convergence along that family of profiles. -/
private theorem moment_radius {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K)
    {n : ℕ} {x : Config 2 n} (hi : Function.Injective x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Fin n → RealTest, (∀ i, IsUnitBumpAt (f i) (x i) δ) →
      dist (mixedMoment μ f) (K n x) < ε := by
  by_contra! hn
  choose f hf hbad using fun r : Set.Ioi (0 : ℝ) => hn r.val r.property
  have ht := tendsto_mixed_moment_of_unit_bump_at hK hi f hf
  obtain ⟨r, hr⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact (hbad r).not_gt hr

private theorem reflected_bump {f : RealTest} {x : Point 2} {δ : ℝ}
    (hf : IsUnitBumpAt f x δ) :
    IsUnitBumpAt (reflectTest f) (QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 x) δ := by
  have he : reflectTest f = (coordinateFieldMirror 0).reflectTest f := by
    apply SchwartzMap.ext
    intro y
    rw [reflectTest_apply, FieldMirror.reflectTest_apply, coordinate_mirror_eq_time_reflection]
  rw [he, ← coordinate_mirror_eq_time_reflection]
  exact hf.reflect_of_isometry (coordinateFieldMirror_reflect_isometry 0)

/-- Independent pinching of both words gives the reflected point kernel.
Either word may be empty. -/
theorem tendsto_inner_words (h : IsMagneticCFTLimit ν z μ R Δ)
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K)
    {n m : ℕ} {x : Config 2 n} {y : Config 2 m}
    (hx : ∀ i, 0 < x i 0) (hy : ∀ j, 0 < y j 0)
    (hi : Function.Injective x) (hj : Function.Injective y)
    {u : ℕ → OrderedTest n} {v : ℕ → OrderedTest m}
    (hu : ∀ i, Joint.Pinches (x i) (fun k => (u k).f i))
    (hv : ∀ j, Joint.Pinches (y j) (fun k => (v k).f j)) :
    Tendsto (fun p : ℕ × ℕ =>
      ⟪(Wick.actualPair h.2.1.reconstruction).word (u p.1),
       (Wick.actualPair h.2.1.reconstruction).word (v p.2)⟫_ℂ) atTop
      (𝓝 (K (n + m)
        (Fin.append (fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (x i)) y) : ℂ)) := by
  simp only [Wick.Pair.inner_word _ (Wick.partner_spec h.2.1.reconstruction)]
  refine Tendsto.ofReal (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, hbound⟩ := moment_radius hK (reflected_append_injective hx hy hi hj) hε
  have hu' := eventually_all.mpr fun i => hu i δ hδ
  have hv' := eventually_all.mpr fun j => hv j δ hδ
  rw [← prod_atTop_atTop_eq]
  filter_upwards [hu'.prod_mk hv'] with p hp
  apply hbound
  refine Fin.addCases (fun i => ?_) (fun j => ?_)
  · simpa only [Wick.reflectedTests, Fin.append_left] using reflected_bump (hp.1 i)
  · simpa only [Wick.reflectedTests, Fin.append_right] using hp.2 j

end StressTensor.IsingIII.OPE.Buffered.Magnetic
