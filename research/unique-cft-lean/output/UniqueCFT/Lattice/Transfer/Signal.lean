module

public import UniqueCFT.Lattice.Transfer.Magnetic
public import UniqueCFT.Lattice.Transfer.Gaussian

/-! A finite noisy readout of the actual bulk spin configuration. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory ProbabilityTheory Filter Entropy Entropy.Transfer QFTModel.Ising3D
open Observation.Gaussian
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {Z : Copies μ ν}
    {A H : ℕ → Finset Site} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The signal may consist of any fixed finite list of weighted spin sums.
The set of sensed sites is allowed to change with the grid. -/
structure SignalTrace (Z : Copies μ ν) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] where
  sites : ℕ → Finset Site
  signal : ∀ n, Pattern (sites n) → E
  limit : Ω → E
  measurable : Measurable limit
  converges : ∀ᵐ ω ∂μ, Tendsto (fun n =>
    signal n (readPattern (sites n) (firstSample Z n ω))) atTop (𝓝 (limit ω))

namespace SignalTrace

variable (S : SignalTrace Z E)

def sample (n : ℕ) (ω : Ω) := S.signal n (readPattern (S.sites n) (firstSample Z n ω))

def likelihood (A : ℕ → Finset Site) (n : ℕ) (a : Pattern (A n)) :=
  Observation.Mixture.density (pair ν.val (A n) (S.sites n) a) (S.signal n)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem sample_measurable (n : ℕ) : Measurable (S.sample n) := by
  have hm : Measurable (readPattern (S.sites n)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact (measurable_of_countable (S.signal n)).comp (hm.comp (firstSample_law Z n).measurable)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem sum_likelihood (A : ℕ → Finset Site) (n : ℕ) (y : E) :
    ∑ a, S.likelihood A n a y = noisyDensity μ (S.sample n) y := by
  let F := fun (_ : Pattern (A n)) (s : Pattern (S.sites n)) => kernel (S.signal n s) y
  have hm := measurable_test _ _ F
  symm
  change (∫ ω, F (readPattern (A n) (firstSample Z n ω))
    (readPattern (S.sites n) (firstSample Z n ω)) ∂μ) = _
  rw [← integral_map (firstSample_law Z n).measurable.aemeasurable hm.aestronglyMeasurable,
    (firstSample_law Z n).map_eq, integral_test]
  rfl

variable [IsProbabilityMeasure μ]

def report (A : ℕ → Finset Site) : Report (fun n => Pattern (A n)) where
  Y := E
  μ := stdGaussian E
  joint := S.likelihood A
  positive n a y := Finset.sum_nonneg fun s _ => mul_nonneg
    (pair_nonneg ν.val a s) (kernel_pos _ _).le
  measurable _ _ := (Observation.Mixture.continuous_density _ _).measurable
  limit := noisyDensity μ S.limit
  law := by
    simp_rw [sum_likelihood]
    exact likelihood_of_signals S.sample_measurable S.measurable S.converges

end SignalTrace

theorem MagneticTrace.invisible_of_reports (r : MagneticTrace Z A) (H : ℕ → Finset Site)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : Report (fun n => Pattern (A n)),
      R.Local (fun _ a => ν.val.toMeasure.real (cylinder a)) r.label ∧
      R.Bounds (fun n => pair ν.val (A n) (H n)) ε) :
    r.InvisibleLimit H := by
  apply decorrelation_of_reports _ h
  intro m k hmk n
  exact ⟨fun p i => p (Fin.castLE hmk i), fun _ => rfl⟩

end UniqueCFT.Transfer
end
