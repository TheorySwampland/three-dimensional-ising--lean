module

public import UniqueCFT.Selection.PotentialObservation
public import UniqueCFT.Selection.PotentialDissipation
public import UniqueCFT.Geometry.LoopExperiment

/-! Physical endpoint observations and their comparison. The geometric
experiment may be built entirely at the fixed physical angle. Its
moving-table test then follows from the analytic change of aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set UniqueCFT.Geometry
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A common compact time and radius test, with auxiliary randomness
supporting the angle window and any geometric measurements. -/
structure AngularProbe (P : AngularProfile) (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  β : Ω → ℝ
  density : ℝ → ℝ
  angleBound : ℝ
  angle : AngleWindow μ β density angleBound
  φ : ℝ → ℝ
  χ : ℝ × ℝ → ℝ
  labelBound : ℝ
  physical : PhysicalDensity φ χ P.a P.b labelBound

variable {P : AngularProfile} {T k : ℕ → ℕ} {A q c : ℝ} {t r : ℕ → ℝ}
  {Z : ℕ → MotionPoint → ℝ}

namespace AngularProbe

/-- The sample space of a physical experiment. -/
abbrev Sample (Ω : Type*) := ((ℝ × ℝ) × ℝ) × Ω

variable (Q : AngularProbe P Ω)

/-- Common testing law for one endpoint. -/
def law (t : ℕ → ℝ) (ij : ℕ × ℕ) : Measure (Sample Ω) :=
  physicalLaw P.a P.b Q.φ Q.χ (t ij.2) Q.μ

/-- Half-potential tested at the fixed physical angle. -/
def reading (t : ℕ → ℝ) (ij : ℕ × ℕ) : ℝ :=
  radiusTest P.a P.b Q.φ Q.χ (physicalAngle Q.μ Q.β P.U (P.scale ij.1)) (t ij.2)

/-- The exact matching condition needed in a loop experiment based at
the physical reading. This step uses no control on the moving table. -/
theorem experiment_test {p : ℕ × ℕ → Sample Ω → LoopMeasurement} {m : ℕ × ℕ → LoopReading}
    (hp : ∀ᶠ ij in iteratedTail, LoopTest (Q.law t ij) (fun z => (p ij z).read) (m ij))
    (hu : ∀ᶠ ij in iteratedTail, ∀ᵐ z ∂Q.law t ij,
      (p ij z).read.potential / 2 = P.U (logRadii z.1) (P.scale ij.1 * Q.β z.2)) :
    Tendsto (fun ij => (∫ z, ((p ij z).bR + (p ij z).bx) / 2 +
      Real.pi * ((p ij z).R + 2 * (p ij z).r + (p ij z).R) * (p ij z).outer
        ∂Q.law t ij) - Q.reading t ij) iteratedTail (𝓝 0) := by
  have := Q.probability
  apply tendsto_const_nhds.congr'
  filter_upwards [hp, hu] with ij hi hi'
  have he := Q.physical.loop_integral (t := t ij.2) (μ := Q.μ) (β := Q.β)
    (η := P.scale ij.1) (U := P.U) (p := p ij) (q := m ij) hi hi'
  exact (sub_eq_zero.mpr he).symm

/-- Observations available to a fixed-angle comparison at an endpoint.
Both the reference work and its physical test vanish. -/
structure Endpoint (T : ℕ → ℕ) (Z : ℕ → MotionPoint → ℝ) (k : ℕ → ℕ) (t : ℕ → ℝ) : Prop
    extends QuietSequence P.table T motionWindow k t where
  reference : Tendsto (fun ij => workAverage P.α P.a P.b P.p (t ij.2) (Z ij.1))
    iteratedTail (𝓝 0)
  integrable : ∀ᶠ ij in iteratedTail, Integrable (Z ij.1 ∘ motionProjection Q.β) (Q.law t ij)
  work : Tendsto (fun ij => ∫ z, Z ij.1 (motionProjection Q.β z) ∂Q.law t ij)
    iteratedTail (𝓝 0)

theorem endpoint (hm : MovingControl P T A q) (hw : WorkControl P T A q c Z)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence P.table T motionWindow k t) :
    Q.Endpoint T Z k t := by
  have := Q.probability
  obtain ⟨hi, he⟩ := hw.physical hm hk ht Q.physical Q.angle
  exact ⟨ht, hw.vanish hm hk ht, hi, he⟩

/-- Rebase a fixed-angle trace onto the actual moving-table sample.
The transferred observable is unchanged. -/
def rebase (hm : MovingControl P T A q) (hk : Tendsto k atTop atTop)
    (ht : QuietSequence P.table T motionWindow k t)
    (hr : Tendsto r atTop (𝓝 0)) (hs : QuietSlices P.α P.a P.b P.raw T r)
    (e : LoopTrace iteratedTail (Q.reading t)) :
    LoopTrace iteratedTail (endpointSample P.table k t) where
  angle := e.angle
  q := e.q
  first := e.first
  second := e.second
  small := e.small
  repair := e.repair
  doubled := e.doubled
  balance := e.balance
  top := e.top
  test := by
    have := Q.probability
    have he := hm.test hk ht hr hs Q.physical.time Q.physical.label Q.angle.sample Q.angle.band
    have hlim := e.test.add he
    rw [add_zero] at hlim
    apply hlim.congr
    intro ij
    unfold reading
    ring

variable {X : Type*} [MetricSpace X] {Y : ℝ → X}

/-- The remaining geometric input compares physical experiments at a
fixed aperture, using only endpoints at a common limiting state. -/
def Comparison (Y : ℝ → X) (T : ℕ → ℕ) (Z : ℕ → MotionPoint → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (t u : ℕ → ℝ) (x : X), StrictMono k →
    Q.Endpoint T Z k t → Q.Endpoint T Z k u →
    Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (Y ∘ u) atTop (𝓝 x) →
    ∃ (e : LoopExperiment (Sample Ω) iteratedTail (Q.reading t))
      (e' : LoopExperiment (Sample Ω) iteratedTail (Q.reading u)),
      Tendsto (fun ij => e.observable ij - e'.observable ij) iteratedTail (𝓝 0)

/-- Transfer the comparison without requiring a limit of either absolute
loop pressure. -/
theorem loops (hm : MovingControl P T A q) (hw : WorkControl P T A q c Z)
    (hr : Tendsto r atTop (𝓝 0)) (hs : QuietSlices P.α P.a P.b P.raw T r)
    (he : Q.Comparison Y T Z) : LoopComparison Y P.table T motionWindow := by
  intro k t u x hk ht hu hx hy
  obtain ⟨e, e', hv⟩ := he k t u x hk (Q.endpoint hm hw hk.tendsto_atTop ht)
    (Q.endpoint hm hw hk.tendsto_atTop hu) hx hy
  exact ⟨Q.rebase hm hk.tendsto_atTop ht hr hs e.trace,
    Q.rebase hm hk.tendsto_atTop hu hr hs e'.trace,
    hv.congr' (e.observable_eq.sub e'.observable_eq)⟩

end AngularProbe
end UniqueCFT.Selection
end
