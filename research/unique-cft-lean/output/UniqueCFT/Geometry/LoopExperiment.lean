module

public import UniqueCFT.Geometry.LoopContact
public import UniqueCFT.Geometry.LoopReading

/-! From two physical repair experiments and the original loop to an
endpoint trace. All radius, time-shift, and angular averages may be
taken jointly. The only observable to compare across endpoints is the
integral of J* − P. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Matching the reference pressure to the original upper wing leaves
only its local graph-change error. -/
theorem LoopMeasurement.upper_difference (p : LoopMeasurement) (s : SineReference)
    (hd : s.factor = p.R + p.r) (hb : s.bulk = p.bulk) :
    p.read.upper - p.read.bulk - s.excess =
      (p.R + p.r) * angleAverage (fun ψ => p.upper ψ - s.reference) := by
  rw [angleAverage_sub_const _ _ p.int_upper]
  simp only [read, SineReference.excess, hd, hb]
  ring

/-- One endpoint, with physical readings and a common test. All
smallness assumptions are on the primitive comparisons and costs. -/
structure LoopExperiment (Ω : Type*) [MeasurableSpace Ω] {ι : Type*}
    (l : Filter ι) (M : ι → ℝ) where
  μ : ι → Measure Ω
  a : ι → ℝ
  loop : ι → Ω → LoopMeasurement
  reference : ι → Ω → LoopReference
  first : ι → Ω → RepairSample
  second : ι → Ω → RepairSample
  q : ι → LoopReading
  m : ι → RepairReading
  m' : ι → RepairReading
  small : Tendsto a l (𝓝[>] 0)
  measured : ∀ᶠ i in l, LoopTest (μ i) (fun u => (loop i u).read) (q i)
  single : ∀ᶠ i in l, RepairTest (μ i) (fun u => (first i u).reduced) (m i)
  doubled : ∀ᶠ i in l, RepairTest (μ i) (fun u => (second i u).reduced) (m' i)
  balanced : ∀ᶠ i in l, ∀ᵐ u ∂μ i, (loop i u).Balanced
  sweep : ReferenceControl l μ (fun i u => (loop i u).read) reference
  match_upper : ∀ᶠ i in l, ∀ᵐ u ∂μ i,
    (reference i u).pos.factor = (loop i u).R + (loop i u).r ∧
    (reference i u).pos.bulk = (loop i u).bulk
  upper : TestedNull l μ (fun i u => ((loop i u).R + (loop i u).r) *
    angleAverage (fun ψ => (loop i u).upper ψ - (reference i u).pos.reference))
  repair : RepairComparison l μ a (fun i u => (loop i u).read) reference first
  repair' : RepairComparison l μ (fun i => 2 * a i) (fun i u => (loop i u).read) reference second
  test : Tendsto (fun i => (∫ u, ((loop i u).bR + (loop i u).bx) / 2 +
    Real.pi * ((loop i u).R + 2 * (loop i u).r + (loop i u).R) * (loop i u).outer ∂μ i) - M i)
    l (𝓝 0)

namespace LoopExperiment

variable {l : Filter ι} {M N : ι → ℝ}

theorem top (e : LoopExperiment Ω l M) :
    TestedError l e.μ (fun i u => (e.loop i u).read.top) := by
  apply e.sweep.top e.measured
  have he := e.match_upper.mono fun i hi => hi.mono fun u hu =>
    ((e.loop i u).upper_difference (e.reference i u).pos hu.1 hu.2).symm
  refine ⟨(e.upper.finite.and he).mono fun _ hi => hi.1.congr hi.2, ?_⟩
  exact Tendsto.congr' (he.mono fun _ hi => integral_congr_ae hi) e.upper.small

/-- All reduced endpoint hypotheses follow from the physical measurements. -/
def trace (e : LoopExperiment Ω l M) : LoopTrace l M :=
  LoopTrace.of_test e.small e.measured e.single e.doubled
    (e.repair.error e.small e.sweep e.measured e.single)
    (e.repair'.error (FourArc.double_tendsto.comp e.small) e.sweep e.measured e.doubled)
    (LoopMeasurement.balance_error e.balanced) e.top
    (by simp only [LoopMeasurement.half_potential]; exact e.test)

/-- Observable before passing to the limiting field. -/
def observable (e : LoopExperiment Ω l M) (i : ι) : ℝ :=
  ∫ u, (e.loop i u).J - (e.loop i u).P ∂e.μ i

theorem observable_eq (e : LoopExperiment Ω l M) :
    e.observable =ᶠ[l] e.trace.observable :=
  e.measured.mono fun _ hi => hi.transfer.value

/-- The two columns may use distinct sample spaces. No bound on
either individual integral or normal pressure is required. -/
theorem difference {Ω' : Type*} [MeasurableSpace Ω']
    (e : LoopExperiment Ω l M) (e' : LoopExperiment Ω' l N)
    (h : Tendsto (fun i => e.observable i - e'.observable i) l (𝓝 0)) :
    Tendsto (fun i => M i - N i) l (𝓝 0) :=
  e.trace.difference e'.trace (h.congr' (e.observable_eq.sub e'.observable_eq))

end LoopExperiment
end UniqueCFT.Geometry
end
