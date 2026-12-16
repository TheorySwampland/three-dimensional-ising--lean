module

public import UniqueCFT.Lattice.Planar.Regular

/-! The plane net is independent of the versions and couplings used
to recover each conditional likelihood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling QFTModel.Ising3D

variable {μ : FieldLaw} (D : Records μ) (hs : D.system.Split)

include hs

/-- Any realization of the reciprocal likelihood on the plane gives
the same correction almost everywhere. -/
theorem q_eq (i : Patch) {q : TemperedField → ℝ}
    (h : Correction globalGerm (localGerm i.coreᶜ) μ.toMeasure q)
    (hr : Reference μ.toMeasure (localGerm i.window) (localGerm i.coreᶜ)
      (localGerm i.ring) q) :
    D.q i =ᵐ[μ.toMeasure] q :=
  reference_map (φ := MeasurableEquiv.refl TemperedField)
    (MeasurePreserving.id μ.toMeasure) measurable_id
    (localGerm_le_globalGerm i.window) (localGerm_le_globalGerm i.window)
    (localGerm_mono i.ring_outside) (localGerm_mono i.ring_outside)
    measurable_id measurable_id measurable_id measurable_id
    (D.correction i) h (D.joined hs i) (D.reference i) hr

theorem update_eq (i : Patch) {q : TemperedField → ℝ}
    (h : Correction globalGerm (localGerm i.coreᶜ) μ.toMeasure q)
    (hr : Reference μ.toMeasure (localGerm i.window) (localGerm i.coreᶜ)
      (localGerm i.ring) q) : D.update i = h.op := by
  have he : (D.correction i).root.op = h.root.op :=
    RecordBound.op_congr _ _ ((D.q_eq hs i h hr).mono fun _ hx => congrArg Real.sqrt hx)
  rw [update, Correction.op, Correction.op, he]

theorem stage_unique (E : Records μ) (i : Patch) :
    D.system.stage i = E.system.stage i := by
  change (D.correction i).stage (localGerm i.window) = (E.correction i).stage (localGerm i.window)
  have he : (D.correction i).op = (E.correction i).op :=
    D.update_eq hs i (E.correction i) (E.reference i)
  rw [Correction.stage, Correction.stage, he]

theorem net_unique (E : Records μ) : D.net = E.net := by
  funext A
  apply le_antisymm
  · refine D.system.net_le.mpr fun i hi => ?_
    rw [D.stage_unique hs E]
    exact E.system.stage_le hi
  · refine E.system.net_le.mpr fun i hi => ?_
    rw [← D.stage_unique hs E]
    exact D.system.stage_le hi

end UniqueCFT.Entropy.Planar.Records
end
