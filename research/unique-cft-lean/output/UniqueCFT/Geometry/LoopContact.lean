module

public import UniqueCFT.Geometry.LoopSine
public import UniqueCFT.Geometry.LoopPressure

/-! The same reference data control the original upper contact and
all opposite-sign contacts of both repairs. The common normal reference
is left in the loop reading and never estimated on its own. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory

/-- The only three reference wings required by the endpoint argument.
The first two read the inner force from opposite sides. At the last
joint the force is read from the negative side only. -/
structure LoopReference where
  pos : SineReference
  neg : SineReference
  exit : SineReference

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Straight sweep replacements and identification of the reference
forces with the corresponding loop observables. -/
structure ReferenceControl (l : Filter ι) (μ : ι → Measure Ω)
    (p : ι → Ω → LoopReading) (c : ι → Ω → LoopReference) : Prop where
  pos : SineControl l μ (fun i u => (c i u).pos)
  neg : SineControl l μ (fun i u => (c i u).neg)
  exit : SineControl l μ (fun i u => (c i u).exit)
  positive : ∀ᶠ i in l, ∀ᵐ u ∂μ i, (p i u).inner = (c i u).pos.full
  negative : ∀ᶠ i in l, ∀ᵐ u ∂μ i, (p i u).inner = (c i u).neg.full
  outer : ∀ᶠ i in l, ∀ᵐ u ∂μ i, (p i u).outer = (c i u).exit.full

/-- Local graph changes, prior to applying (88). The cost of replacing
the cosine moments is multiplied by the aperture. -/
structure WingComparison (l : Filter ι) (μ : ι → Measure Ω) (a : ι → ℝ)
    (p : ι → Ω → LoopReading) (c : ι → Ω → LoopReference) (w : ι → Ω → WingReading) : Prop where
  pos : TestedNull l μ (fun i u => (w i u).pos - (c i u).pos.excess)
  neg : TestedNull l μ (fun i u => (w i u).neg - (c i u).neg.excess)
  normal : TestedError l μ (fun i u => a i * ((w i u).pressure - (p i u).pressure))

/-- A single physical repair, including its rotational balance and
interior cost. The initial same-sign contact compares directly to the
original lower contact. -/
structure RepairComparison (l : Filter ι) (μ : ι → Measure Ω) (a : ι → ℝ)
    (p : ι → Ω → LoopReading) (c : ι → Ω → LoopReference) (s : ι → Ω → RepairSample) : Prop where
  pressure : PressureControl l μ a p s
  start : TestedError l μ (fun i u => (s i u).reduced.lower - (p i u).lower)
  first : WingComparison l μ a p c (fun i u => (s i u).reduced.first)
  second : WingComparison l μ a p c (fun i u => (s i u).reduced.second)
  third : WingComparison l μ a p c (fun i u => (s i u).reduced.third)
  exit : TestedNull l μ (fun i u => (s i u).reduced.exit - (c i u).exit.excess)

open scoped Topology

variable {l : Filter ι} {μ : ι → Measure Ω} {a : ι → ℝ}
    {p : ι → Ω → LoopReading} {q : ι → LoopReading} {c : ι → Ω → LoopReference}

theorem ReferenceControl.top (h : ReferenceControl l μ p c)
    (hp : ∀ᶠ i in l, LoopTest (μ i) (p i) (q i))
    (ht : TestedNull l μ (fun i u => (p i u).upper - (p i u).bulk - (c i u).pos.excess)) :
    TestedError l μ (fun i u => (p i u).top) :=
  h.pos.replace ht (hp.mono fun _ hi => hi.top.integrable) h.positive

theorem WingComparison.error {w : ι → Ω → WingReading} {v : ι → WingReading}
    (h : WingComparison l μ a p c w) (hc : ReferenceControl l μ p c)
    (hp : ∀ᶠ i in l, LoopTest (μ i) (p i) (q i))
    (hw : ∀ᶠ i in l, WingTest (μ i) (w i) (v i)) : WingError l μ a p w :=
  ⟨hc.pos.replace h.pos ((hw.and hp).mono fun _ hi => (hi.1.pos.sub hi.2.inner).integrable)
      hc.positive,
    hc.neg.replace h.neg ((hw.and hp).mono fun _ hi => (hi.1.neg.sub hi.2.inner).integrable)
      hc.negative, h.normal⟩

theorem RepairComparison.error {s : ι → Ω → RepairSample} {m : ι → RepairReading}
    (h : RepairComparison l μ a p c s) (ha : Tendsto a l (𝓝[>] 0))
    (hc : ReferenceControl l μ p c) (hp : ∀ᶠ i in l, LoopTest (μ i) (p i) (q i))
    (hs : ∀ᶠ i in l, RepairTest (μ i) (fun u => (s i u).reduced) (m i)) :
    RepairError l μ a p (fun i u => (s i u).reduced) :=
  h.pressure.repair_error ha h.start
    (h.first.error hc hp (hs.mono fun _ hi => hi.first))
    (h.second.error hc hp (hs.mono fun _ hi => hi.second))
    (h.third.error hc hp (hs.mono fun _ hi => hi.third))
    (hc.exit.replace h.exit ((hs.and hp).mono fun _ hi => (hi.1.exit.sub hi.2.outer).integrable)
      hc.outer)

end UniqueCFT.Geometry
end
