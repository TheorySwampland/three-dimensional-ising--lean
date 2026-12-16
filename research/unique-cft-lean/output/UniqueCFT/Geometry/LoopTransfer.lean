module

public import UniqueCFT.Geometry.LoopAverage

/-! From estimates on a common radius test to endpoint comparison.
Each estimate is a signed tested error. Absolute error bounds are
sufficient. The test measure may depend on the index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open MeasureTheory Filter
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : ι → Measure Ω}

/-- Vanishing of an error after testing. Integrability of the raw readings
is supplied independently by the corresponding tests. -/
def TestedError (l : Filter ι) (μ : ι → Measure Ω) (f : ι → Ω → ℝ) : Prop :=
  Tendsto (fun i => ∫ p, f i p ∂μ i) l (𝓝 0)

/-- Absolute error estimates may be used in place of signed ones. -/
theorem TestedError.of_abs {f : ι → Ω → ℝ}
    (h : Tendsto (fun i => ∫ p, |f i p| ∂μ i) l (𝓝 0)) :
    TestedError l μ f := by
  refine squeeze_zero_norm (fun i => ?_) h
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f i) (μ := μ i)

theorem TestedError.tendsto {f : ι → Ω → ℝ} {v : ι → ℝ}
    (h : TestedError l μ f) (ht : ∀ᶠ i in l, Tested (μ i) (f i) (v i)) :
    Tendsto v l (𝓝 0) :=
  Tendsto.congr' (ht.mono fun _ hi => hi.value) h

/-- Three local replacement estimates at one opposite-sign joint.
The factor a appears only on the normal component. -/
structure WingError (l : Filter ι) (μ : ι → Measure Ω) (a : ι → ℝ)
    (p : ι → Ω → LoopReading) (w : ι → Ω → WingReading) : Prop where
  pos : TestedError l μ (fun i u => (w i u).pos - (p i u).inner)
  neg : TestedError l μ (fun i u => (w i u).neg - (p i u).inner)
  pressure : TestedError l μ (fun i u => a i * ((w i u).pressure - (p i u).pressure))

/-- The measured repair conditions before applying the test to the
components. The torque estimate includes the remaining arc interiors. -/
structure RepairError (l : Filter ι) (μ : ι → Measure Ω) (a : ι → ℝ)
    (p : ι → Ω → LoopReading) (w : ι → Ω → RepairReading) : Prop where
  start : TestedError l μ (fun i u => (w i u).lower - (p i u).lower)
  first : WingError l μ a p (fun i u => (w i u).first)
  second : WingError l μ a p (fun i u => (w i u).second)
  third : WingError l μ a p (fun i u => (w i u).third)
  finish : TestedError l μ (fun i u => (w i u).exit - (p i u).outer)
  torque : TestedError l μ (fun i u => (w i u).torque (a i) (p i u).bulk)

variable {a M : ι → ℝ} {p : ι → Ω → LoopReading} {q : ι → LoopReading}
    {w w' : ι → Ω → RepairReading} {m m' : ι → RepairReading}

theorem WingError.transfer {s : ι → Ω → WingReading} {v : ι → WingReading}
    (h : WingError l μ a p s) (hp : ∀ᶠ i in l, LoopTest (μ i) (p i) (q i))
    (hs : ∀ᶠ i in l, WingTest (μ i) (s i) (v i)) :
    WingTransfer l a (fun i => (q i).inner) (fun i => (q i).pressure) v :=
  ⟨h.pos.tendsto ((hs.and hp).mono fun _ hi => hi.1.pos.sub hi.2.inner),
    h.neg.tendsto ((hs.and hp).mono fun _ hi => hi.1.neg.sub hi.2.inner),
    h.pressure.tendsto ((hs.and hp).mono fun i hi =>
      (hi.1.pressure.sub hi.2.pressure).scale (a i))⟩

theorem RepairError.transfer (h : RepairError l μ a p w)
    (hp : ∀ᶠ i in l, LoopTest (μ i) (p i) (q i))
    (hw : ∀ᶠ i in l, RepairTest (μ i) (w i) (m i)) :
    RepairTransfer l a q m :=
  ⟨h.start.tendsto ((hw.and hp).mono fun _ hi => hi.1.lower.sub hi.2.lower),
    h.first.transfer hp (hw.mono fun _ hi => hi.first),
    h.second.transfer hp (hw.mono fun _ hi => hi.second),
    h.third.transfer hp (hw.mono fun _ hi => hi.third),
    h.finish.tendsto ((hw.and hp).mono fun _ hi => hi.1.exit.sub hi.2.outer),
    h.torque.tendsto ((hw.and hp).mono fun i hi => hi.1.torque hi.2 (a i))⟩

/-- Assemble the two-scale comparison from local estimates on a common test.
The function M is compared with one half of the raw loop potential. -/
def LoopTrace.of_test
    (ha : Tendsto a l (𝓝[>] 0))
    (hp : ∀ᶠ i in l, LoopTest (μ i) (p i) (q i))
    (hw : ∀ᶠ i in l, RepairTest (μ i) (w i) (m i))
    (hw' : ∀ᶠ i in l, RepairTest (μ i) (w' i) (m' i))
    (h : RepairError l μ a p w)
    (h' : RepairError l μ (fun i => 2 * a i) p w')
    (hb : TestedError l μ (fun i u => (p i u).balance))
    (ht : TestedError l μ (fun i u => (p i u).top))
    (hm : Tendsto (fun i => (∫ u, (p i u).potential / 2 ∂μ i) - M i) l (𝓝 0)) :
    LoopTrace l M where
  angle := a
  q := q
  first := m
  second := m'
  small := ha
  repair := h.transfer hp hw
  doubled := h'.transfer hp hw'
  balance := hb.tendsto (hp.mono fun _ hi => hi.balance)
  top := ht.tendsto (hp.mono fun _ hi => hi.top)
  test := by
    apply hm.congr'
    filter_upwards [hp] with i hi
    rw [integral_div, hi.potential.value]

end UniqueCFT.Geometry
end
