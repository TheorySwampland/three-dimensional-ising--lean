module

public import UniqueCFT.Lattice.Report.Null.FixedMean

/-! The finite exterior mean criterion applies to each actual lattice
report before passing to a limit in report scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Instrument Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure (Site → A)} {Q : Site → (Site → A) → Law A}
    {f g : (Site → A) → ℝ} {O S : Finset Site} {x : Site → A} {a : A}

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem record_reads (O : Finset Site) (x : Site → A) :
    Reads O ((record O x).indicator fun _ => (1:ℝ)) := by
  intro y z hyz
  have he : y ∈ record O x ↔ z ∈ record O x :=
    ⟨fun hy j hj => (hyz j hj).symm.trans (hy j hj),
      fun hz j hj => (hyz j hj).trans (hz j hj)⟩
  simp only [Set.indicator,he]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] in
theorem pair_mean (h : ∀ u : (Site → A) → ℝ, Reads O u →
    (∫ y, u y * f y ∂μ) = ∫ y, u y * g y ∂μ) : fixedMean μ O x f = fixedMean μ O x g := by
  refine congrArg (· / μ.real (record O x)) ?_
  simpa only [←Set.indicator_mul_left,one_mul,integral_indicator (measurable_record O x)] using
    h _ (record_reads O x)

theorem actual {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (W : Allowed P s) (a : P.menu.A) : Lawful (table W.copies ν.val) W.conditional a :=
  ⟨law_continuous W, fun _ _ hd _ _ hf =>
    pair_mean (fun _ hu => exterior_mean W a hd hu hf)⟩

end UniqueCFT.Report.Null
end
