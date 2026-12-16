module

public import UniqueCFT.Entropy.Planar.Update
public import UniqueCFT.Entropy.Planar.Compression
public import UniqueCFT.Entropy.Planar.Basis.Definition

/-! One reference window acts through its real multiplication operators
and one local resampling projection. Cutting this algebra down by the
projection leaves scalar conditional readings on the intervening ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Correction

open MeasureTheory Filter

variable {α : Type*} {m n v r : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    [Fact (m ≤ m₀)] {q f : α → ℝ} (h : Correction m n μ q)

variable (v) in
/-- The algebra of the reference window and its update. -/
def stage : VonNeumannAlgebra (Space m μ) :=
  (dual (insert h.op (readings m v μ))).commutant

theorem stage_le {T : VonNeumannAlgebra (Space m μ)} :
    h.stage v ≤ T ↔ h.op ∈ T ∧ ∀ x ∈ readings m v μ, x ∈ T := by
  change algebra (fun _ => insert h.op (readings m v μ)) ∅ ≤ T ↔ _
  rw [algebra_le]
  exact Set.forall_mem_insert

theorem mem_stage : h.op ∈ h.stage v := (h.stage_le.mp le_rfl).1

theorem reading_mem {T : Op (Space m μ)} (ht : T ∈ readings m v μ) :
    T ∈ h.stage v := (h.stage_le.mp le_rfl).2 T ht

variable [IsFiniteMeasure μ]

/-- Each bounded local multiplier compresses to a bounded multiplier
on the reference ring times the update projection. -/
theorem compress (hv : Reference μ v n r q) (hr : r ≤ n)
    (hf : RecordBound μ m f) (hfv : AEStronglyMeasurable[v] f μ) :
    h.op * hf.op * h.op = ((hf.cond r).mono (hr.trans h.sub)).op * h.op := by
  let hg := (hf.cond r).mono (hr.trans h.sub)
  have he : (((hf.mul h.record).cond n).mono h.sub).op = hg.op :=
    RecordBound.op_congr _ _ (hv _ hfv hf.bound)
  have ha : h.root.op * hf.op * h.root.op = (hf.mul h.record).op := by
    rw [(h.root.op_commute hf).eq, mul_assoc, h.root_square, hf.op_mul]
  apply ContinuousLinearMap.ext
  intro x
  let y := projection μ h.sub (h.root.op x)
  have hy : AEStronglyMeasurable[n] y.val μ := projection_adapted μ h.sub _
  change h.root.op (projection μ h.sub ((h.root.op * hf.op * h.root.op) y)) =
    (hg.op * h.root.op) y
  rw [ha, RecordBound.project_product _ h.sub hy, he, (hg.op_commute h.root).eq]
  rfl

theorem abelian (hv : Reference μ v n r q) (hr : r ≤ n) (hrv : r ≤ v) :
    AbelianCorner h.op (h.stage v) := by
  apply compressed_commute h.starProjection readings_one readings_selfAdjoint
    readings_commute readings_mul
  rintro _ ⟨f, hf, hm, rfl⟩
  let hg := (hf.cond r).mono (hr.trans h.sub)
  exact ⟨hg.op, ⟨_, hg, (hf.cond r).measurable.mono hrv, rfl⟩,
    h.commutes_reading hg ((hf.cond r).measurable.mono hr), h.compress hv hr hf hm⟩

end UniqueCFT.Entropy.Planar.Correction
end
