module

public import UniqueCFT.Selection.Loop.Measurement
public import UniqueCFT.Selection.Loop.RepairControl

/-! Assemble the physical angular experiment. At this stage every
finite-mesh test, both torque identities, force matching and the
half-potential identity have been proved from the lattice data. The
remaining hypotheses concern limits of the specified local readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Filter MeasureTheory UniqueCFT.Geometry Entropy.Sweep
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {S : Finset Site → ℝ} {M : ℝ}

/-- Only local pressure comparisons and the scaled interior integral
are needed for a single actual repair. -/
structure RepairLimit (Q : AngularProbe P Ω) (h : LoopData P S M) (a : RepairAperture P)
    (t : ℕ → ℝ) : Prop where
  interior : Tendsto (fun ij => a.atPair ij *
    ∫ z, (Q.series h.entropy a t ij z).cost ∂Q.law t ij) iteratedTail (𝓝 0)
  start : TestedError iteratedTail (Q.law t) (fun ij z =>
    (Q.series h.entropy a t ij z).reduced.lower - (Q.loop h t ij z).read.lower)
  first : WingComparison iteratedTail (Q.law t) a.atPair (fun ij z => (Q.loop h t ij z).read)
    (Q.baseline h t) (fun ij z => (Q.series h.entropy a t ij z).reduced.first)
  second : WingComparison iteratedTail (Q.law t) a.atPair (fun ij z => (Q.loop h t ij z).read)
    (Q.baseline h t) (fun ij z => (Q.series h.entropy a t ij z).reduced.second)
  third : WingComparison iteratedTail (Q.law t) a.atPair (fun ij z => (Q.loop h t ij z).read)
    (Q.baseline h t) (fun ij z => (Q.series h.entropy a t ij z).reduced.third)
  exit : TestedNull iteratedTail (Q.law t) (fun ij z =>
    (Q.series h.entropy a t ij z).reduced.exit - (Q.baseline h t ij z).exit.excess)

/-- Estimates shared by both apertures. -/
structure ContactLimit (Q : AngularProbe P Ω) (h : LoopData P S M) (t : ℕ → ℝ) : Prop where
  pos : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).pos)
  neg : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).neg)
  exit : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).exit)
  upper : TestedNull iteratedTail (Q.law t) (fun ij z =>
    ((Q.loop h t ij z).R + (Q.loop h t ij z).r) * Geometry.angleAverage
      (fun ψ => (Q.loop h t ij z).upper ψ - (Q.baseline h t ij z).pos.reference))

variable {Q : AngularProbe P Ω} {h : LoopData P S M} {t : ℕ → ℝ}
    {a b : RepairAperture P}

theorem RepairLimit.comparison (ha : Q.RepairLimit h a t) :
    RepairComparison iteratedTail (Q.law t) a.atPair (fun ij z => (Q.loop h t ij z).read)
      (Q.baseline h t) (Q.series h.entropy a t) :=
  ⟨Q.series_control h.entropy a t
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl) ha.interior,
    ha.start, ha.first, ha.second, ha.third, ha.exit⟩

theorem ContactLimit.control (hc : Q.ContactLimit h t) :
    ReferenceControl iteratedTail (Q.law t) (fun ij z => (Q.loop h t ij z).read)
      (Q.baseline h t) :=
  ⟨hc.pos, hc.neg, hc.exit,
    Eventually.of_forall fun ij => Eventually.of_forall fun z => (Q.forces h t ij z).1,
    Eventually.of_forall fun ij => Eventually.of_forall fun z => (Q.forces h t ij z).2.1,
    Eventually.of_forall fun ij => Eventually.of_forall fun z => (Q.forces h t ij z).2.2⟩

/-- Only the original angular measurement remains visible when comparing
two endpoints. In particular it does not depend on the repair multiplier. -/
def original (Q : AngularProbe P Ω) (h : LoopData P S M) (t : ℕ → ℝ) (ij : ℕ × ℕ) : ℝ :=
  ∫ z, (Q.loop h t ij z).J - (Q.loop h t ij z).P ∂Q.law t ij

theorem experiment (hl : Q.localRadii) (hc : Q.ContactLimit h t)
    (ha : Q.RepairLimit h a t) (hb : Q.RepairLimit h b t)
    (he : ∀ i, b.angle i = 2 * a.angle i) :
    ∃ e : LoopExperiment (Sample Ω) iteratedTail (Q.reading t), e.observable = Q.original h t := by
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice (Q.loop_finite h t)
  obtain ⟨m,hm⟩ := Q.series_test h.entropy a t
  obtain ⟨n,hn⟩ := Q.series_test h.entropy b t
  have hd : b.atPair = fun ij => 2 * a.atPair ij := funext fun ij => he ij.1
  have hv := hb.comparison
  rw [hd] at hv
  exact ⟨⟨Q.law t, a.atPair, Q.loop h t, Q.baseline h t, Q.series h.entropy a t,
    Q.series h.entropy b t, q, m, n, a.limit, Eventually.of_forall hq,
    Eventually.of_forall hm, Eventually.of_forall hn,
    Eventually.of_forall fun ij => Eventually.of_forall (Q.loop_balance h t ij), hc.control,
    Eventually.of_forall fun ij => Eventually.of_forall (Q.upper_match h t ij), hc.upper,
    ha.comparison, hv, Q.experiment_test (p := Q.loop h t) (Eventually.of_forall hq)
      (Eventually.of_forall (Q.loop_reading h hl t))⟩, rfl⟩

end UniqueCFT.Selection.AngularProbe
end
