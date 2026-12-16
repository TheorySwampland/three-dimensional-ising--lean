module

public import UniqueCFT.Conformal.ObservationBoundCellProfile
public import UniqueCFT.Conformal.ObservationBoundCellReport

/-! Estimates for either endpoint of an actual supported change, in the
units of its layer. Both charts have distortion at most two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Overlap Spin Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point 2)} {D : Finset Site} {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v : ↥D → E}
    {ν : CriticalState} {p : NormalizationTest} {Δ r M R w B K : ℝ}
    {P : Grid M⁻¹} {z b c x₀ : Point 2} {φ ψ χ dose : Point 2 → ℝ}

namespace PatchStep

variable (h : PatchStep R w B z b c x₀ φ ψ)
include h

theorem cell_distortion (hr : w ≤ r) (hc : χ = φ ∨ χ = ψ)
    {x y : Point 2} (hx : x ∈ patchDomain w r) (hy : y ∈ patchDomain w r) :
    let F := fun x => r⁻¹ • patchMap z b c χ (x₀ + r • x)
    ‖y - x‖ ≤ 2 * ‖F y - F x‖ ∧ ‖F y - F x‖ ≤ 2 * ‖y - x‖ := by
  have hi := h.interpolation hr 0
  rcases hc with rfl|rfl
  · have ht : (0 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    simpa only [Probe.line_zero,scaledMap,sub_zero,dist_eq_norm] using
      And.intro (hi.lower ht hy hx) (hi.upper ht hy hx)
  · have ht : (1 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    simpa only [Probe.line_one,scaledMap,sub_zero,dist_eq_norm] using
      And.intro (hi.lower ht hy hx) (hi.upper ht hy hx)

/-- Uniform for either deformation endpoint, arbitrary additional fixed
mask in the dose, and every admissible observation submeasure. -/
theorem cells (hr : w ≤ r) (hc : χ = φ ∨ χ = ψ)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) (hd : DoseBound r Δ dose w x₀)
    (hm : μ ≤ volume.restrict (patchDomain w r))
    (hM : 0 < M) (hf : doseFactor ν p Δ r M⁻¹ ≤ K)
    (hv : CellVectors ν p Δ r P (amplitude r Δ dose z b c x₀ χ)
      (fun x => patchMap z b c χ (x₀ + r • x)) L v) :
    CellBound ν (profileCost 2 (8 * Real.sqrt K)) 2 (r*M) (patchDomain w r) L v := by
  have hu : ∀ᵐ x ∂μ, x ∈ patchDomain w r := ae_mono hm (ae_restrict_mem measurableSet_closedBall)
  apply hv.bound (h.scale.width.trans_le hr) hM (hm.trans Measure.restrict_le_self)
    hf _ (hu.mono fun _ hx _ => hx) (by norm_num)
    (fun _ hx _ hy => (h.cell_distortion hr hc hx hy).1)
    (fun _ hx _ hy => (h.cell_distortion hr hc hx hy).2)
  filter_upwards [hu] with x hx
  have ha := h.amplitudes hr hlo hhi hd hx
  rcases hc with rfl|rfl
  · exact ha.1
  · exact ha.2.1

end PatchStep
end UniqueCFT.Observation.Deformation
end
