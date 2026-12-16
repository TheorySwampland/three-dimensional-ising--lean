module

public import UniqueCFT.Entropy.Planar.AEReference

/-! A unitary associated with completed records intertwines conditional
projections, corrections and all operators of each reference window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.AETransport

open MeasureTheory Filter Geometry.Wedge

variable {α : Type*} {m n v n' v' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)]
    {φ : α ≃ᵐ α} {q q' : α → ℝ} (h : AETransport m μ φ)

theorem conjugate_projection (b : n ≤ m) (b' : n' ≤ m)
    (hn : Adapted μ n' n φ) (hn' : Adapted μ n n' φ.symm) :
    h.motion.conjStarAlgEquiv (projection μ b) = projection μ b' := by
  apply operator_ext
  intro x
  obtain ⟨y,rfl⟩ := h.motion.surjective x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,h.motion.symm_apply_apply]
  have he := condExp_pull_ae h.preserving (b.trans (Fact.out : m ≤ m₀))
    (b'.trans (Fact.out : m ≤ m₀)) hn hn' ((Lp.memLp y.val).integrable (by norm_num))
  exact (h.motion_ae _).trans ((h.preserving.quasiMeasurePreserving.ae_eq_comp
    (projection_ae μ b y)).trans (he.trans ((condExp_congr_ae (h.motion_ae y).symm).trans
      (projection_ae μ b' _).symm)))

omit [Fact (m ≤ m₀)] [IsFiniteMeasure μ] in
include h in
theorem inverse_weight (he : q ∘ φ =ᵐ[μ] q') :
    q' ∘ φ.symm =ᵐ[μ] q := by
  filter_upwards [h.symm.preserving.quasiMeasurePreserving.ae_eq_comp he] with ω hω
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hω.symm

variable (c : Correction m n μ q) (d : Correction m n' μ q')

theorem conjugate_update (hn : Adapted μ n' n φ) (hn' : Adapted μ n n' φ.symm)
    (he : q ∘ φ =ᵐ[μ] q') : h.motion.conjStarAlgEquiv c.op = d.op := by
  have hs : h.motion.conjStarAlgEquiv c.root.op = d.root.op := by
    rw [h.multiplier]
    exact RecordBound.op_congr _ _ (he.mono fun _ hx => congrArg Real.sqrt hx)
  rw [Correction.op,Correction.op,map_mul,map_mul,h.conjugate_projection _ _ hn hn',hs]

theorem conjugate_stage_le (hv : Adapted μ v' v φ)
    (hn : Adapted μ n' n φ) (hn' : Adapted μ n n' φ.symm) (he : q ∘ φ =ᵐ[μ] q') :
    conjugate h.motion (c.stage v) ≤ d.stage v' := by
  rw [conjugate_le, Correction.stage_le]
  constructor
  · apply mem_conjugate.mpr
    change h.motion.conjStarAlgEquiv c.op ∈ d.stage v'
    rw [h.conjugate_update c d hn hn' he]
    exact d.mem_stage
  intro x hx
  apply mem_conjugate.mpr
  exact d.reading_mem (h.reading hv hx)

theorem conjugate_stage (hv : Adapted μ v' v φ) (hv' : Adapted μ v v' φ.symm)
    (hn : Adapted μ n' n φ) (hn' : Adapted μ n n' φ.symm) (he : q ∘ φ =ᵐ[μ] q') :
    d.stage v' = conjugate h.motion (c.stage v) := by
  refine le_antisymm ?_ (h.conjugate_stage_le c d hv hn hn' he)
  have hs := h.symm.conjugate_stage_le d c hv' hn' hn (h.inverse_weight he)
  rw [h.motion_symm, conjugate_le] at hs
  exact hs

end UniqueCFT.Entropy.Planar.AETransport
end
