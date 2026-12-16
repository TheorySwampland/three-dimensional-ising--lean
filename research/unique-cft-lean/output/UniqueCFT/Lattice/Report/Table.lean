module

public import UniqueCFT.Lattice.Report.Spin
public import UniqueCFT.Observation.CellLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The law of the whole reported table. Sample the microscopic spins
and, conditional on them, take a product of the finite letter laws.
Every finite marginal agrees with direct finite sampling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I A : Type*} [Fintype A] [MeasurableSpace A]

namespace Law

/-- The discrete measure associated with a finite law. -/
def measure (p : Law A) : Measure A := Observation.finiteLaw p.mass

instance (p : Law A) : IsProbabilityMeasure p.measure :=
  Observation.finiteLaw_probability (fun a => (p.positive a).le) p.total

variable [MeasurableSingletonClass A]

theorem measure_singleton (p : Law A) (a : A) : p.measure {a} = ENNReal.ofReal (p.mass a) := by
  simp [measure, Observation.finiteLaw, Set.indicator]

theorem integral_eq_mean (p : Law A) (f : A → ℝ) : (∫ a, f a ∂p.measure) = p.mean f :=
  Observation.integral_finiteLaw (fun a => (p.positive a).le) f

theorem array_measure [Fintype I] [DecidableEq I] (p : I → Law A) :
    (Law.array p).measure = Measure.pi (fun i => (p i).measure) := by
  apply Measure.ext_of_singleton
  intro a
  rw [measure_singleton, Measure.pi_singleton]
  simp_rw [measure_singleton]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => ((p i).positive _).le)

end Law

theorem measurable_of_finite_support {Y : Type*} [MeasurableSpace Y]
    (S : Finset Site) (F : SpinConfiguration → Y)
    (h : ∀ σ τ, (∀ i ∈ S, σ i = τ i) → F σ = F τ) : Measurable F := by
  let f := fun x : ↥S → Bool => F (extendSpin S x)
  have hf : F = f ∘ S.restrict := by
    funext σ
    exact h _ _ fun i hi => by simp [extendSpin, hi]
  rw [hf]
  exact (measurable_of_finite f).comp (Finset.measurable_restrict _)

namespace Instrument

variable (K : I → Instrument A)

/-- Full-table distribution with the spin sample held fixed. -/
def conditional (σ : SpinConfiguration) : Measure (I → A) :=
  Measure.infinitePi fun i => ((K i).kernel σ).measure

instance (σ : SpinConfiguration) : IsProbabilityMeasure (conditional K σ) := by
  unfold conditional
  infer_instance

theorem measurable_conditional : Measurable (conditional K) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => Measurable fun σ => conditional K σ t)
    (s := measurableCylinders (fun _ : I => A)) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) ?_ ?_ ?_
  · intro t ht
    obtain ⟨s, S, hs, rfl⟩ := (mem_measurableCylinders t).mp ht
    apply measurable_of_finite_support (s.biUnion fun i => (K i).sites)
    intro σ τ he
    have h : (fun i : ↥s => ((K i.val).kernel σ).measure) =
        (fun i : ↥s => ((K i.val).kernel τ).measure) := by
      funext i
      exact congrArg Law.measure ((K i.val).kernel_eq fun x hx =>
        he x (Finset.mem_biUnion.mpr ⟨i.val, i.property, hx⟩))
    simp only [conditional, Measure.infinitePi_cylinder (X := fun _ : I => A) (s := s) _ hs]
    rw [h]
  · intro t ht h
    simpa only [measure_compl ht (measure_ne_top _ _), measure_univ] using
      (Measurable.const_sub h (1 : ENNReal))
  · intro f hd hf h
    simpa only [measure_iUnion hd hf] using Measurable.tsum h

/-- The true infinite table obtained by mixing the independent records
over the original spin state. -/
def table (ν : ProbabilityMeasure SpinConfiguration) : Measure (I → A) :=
  ν.toMeasure.bind (conditional K)

instance (ν : ProbabilityMeasure SpinConfiguration) : IsProbabilityMeasure (table K ν) where
  measure_univ := by
    rw [table, Measure.bind_apply MeasurableSet.univ (measurable_conditional K).aemeasurable]
    simp

variable [MeasurableSingletonClass A]

/-- Marginal equality for any finite set of reports. No approximation
by finite-volume Gibbs states occurs here. -/
theorem table_restrict (ν : ProbabilityMeasure SpinConfiguration) (s : Finset I) :
    (table K ν).map s.restrict = ((array fun i : ↥s => K i.val).law ν).measure := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (Finset.measurable_restrict s) (measurableSet_singleton x),
    table, Measure.bind_apply ((measurableSet_singleton x).preimage (Finset.measurable_restrict s))
      (measurable_conditional K).aemeasurable, Law.measure_singleton]
  let P := array fun i : ↥s => K i.val
  change _ = ENNReal.ofReal (∫ σ, (P.kernel σ).mass x ∂ν.toMeasure)
  rw [ofReal_integral_eq_lintegral_ofReal ((P.locality x).integrable ν)
    (Filter.Eventually.of_forall fun σ => ((P.kernel σ).positive x).le)]
  apply lintegral_congr
  intro σ
  change conditional K σ (cylinder s {x}) = _
  rw [conditional, Measure.infinitePi_cylinder _ (measurableSet_singleton x),
    ← Law.array_measure, Law.measure_singleton]
  rfl

theorem table_cylinder (ν : ProbabilityMeasure SpinConfiguration) (s : Finset I) (x : ↥s → A) :
    (table K ν).real (cylinder s {x}) = ((array fun i : ↥s => K i.val).law ν).mass x := by
  rw [Measure.real_def, cylinder, ← Measure.map_apply (Finset.measurable_restrict s)
    (measurableSet_singleton x), table_restrict, Law.measure_singleton,
    ENNReal.toReal_ofReal (Law.positive _ _).le]

end Instrument
end UniqueCFT.Report
end
