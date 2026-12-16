module

public import UniqueCFT.Conformal.ObservationBoundCellPhysical
public import UniqueCFT.Conformal.Probe.LocalReports
import Mathlib.Tactic.Linarith

/-! Actual exterior reports before the microscopic limit. Orthogonality and
visibility hold throughout the working box, while the dose is estimated
only near the changing patch. There is no condition on distant doses. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Overlap Spin Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point 2)} {D S : Finset Site}
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v a : ↥S → E}
    {ν : CriticalState} {p : NormalizationTest} {Δ M r w W K R B J : ℝ}
    {P : Grid M⁻¹} {z b c b' c' x₀ : Point 2} {φ ψ χ d d' : Point 2 → ℝ}

/-- A pair of regular stages has one visibility constant at every
resolution. The local patch width plays no role in this assertion. -/
theorem RegularStage.interactions (hreg : RegularStage W z b c φ)
    (hreg' : RegularStage W z b' c' χ) (D : Finset Site)
    (hr : 0 < r) (hL : 18 ≤ J)
    (hu : ∀ᵐ x ∂μ, d x ≠ 0 → ‖x-z‖ ≤ W)
    (hu' : ∀ᵐ x ∂μ, d' x ≠ 0 → ‖x-z‖ ≤ W)
    (hv : ∀ i : ↥S, ⇑(L (v i)) =ᵐ[μ] patchProfile ν p Δ P d z b c φ i.val)
    (ha : ∀ i : ↥S, ⇑(L (a i)) =ᵐ[μ] patchProfile ν p Δ P d' z b' c' χ i.val)
    (u : ℝ) (h : 0 < u) (hs : 1 ≤ u * (r*M)) (ht : 1 ≤ u * (r*M)) :
    InteractionRange (boxArray D v) (boxArray D a) (u * (r*M)) (J * (u * (r*M))) := by
  have hm := patchProfile_support D hr hu hv
  have hi := patchProfile_support D hr hu' ha
  have hc := hm.common hi (E := L) (v := boxArray D v) (a := boxArray D a)
    (fun _ => .rfl) (fun _ => .rfl)
  refine hc.interactionRange (M := 4) (by norm_num) ?_ (by linarith) h hs ht
  intro x hx y hy
  rw [← smul_sub,← smul_sub,norm_smul,norm_smul,mul_left_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith only [hreg'.upper (x := y) (y := x) hy hx,hreg.lower (x := y) (y := x) hy hx]

/-- The physical step yields the exact local report hypotheses, for any
finite containing box and any exterior submeasure. The width ratio and
the grid resolution are kept separate. -/
theorem PatchStep.localReports (h : PatchStep R w B z b c x₀ φ ψ)
    (hr : w ≤ r) (hM : 0 < M) (hs : 1 ≤ (w/r) * (r*M)) (hL : 18 ≤ J)
    (hf : doseFactor ν p Δ r M⁻¹ ≤ K) (hm : μ ≤ volume)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1)
    (hreg : RegularStage W z b c φ) (hreg' : RegularStage W z b' c' χ)
    (hcenter : ‖x₀-z‖ ≤ W)
    (hu : ∀ᵐ x ∂μ, d x ≠ 0 → ‖x-z‖ ≤ W)
    (hu' : ∀ᵐ x ∂μ, d' x ≠ 0 → ‖x-z‖ ≤ W)
    (hd : ∀ᵐ x ∂μ, ‖x-x₀‖ ≤ 64*w → |d x * r ^ (3/2-Δ)| ≤ 4)
    (hd' : ∀ᵐ x ∂μ, ‖x-x₀‖ ≤ 64*w → |d' x * r ^ (3/2-Δ)| ≤ 4)
    (hv : ∀ i : ↥S, ⇑(L (v i)) =ᵐ[μ] patchProfile ν p Δ P d z b c φ i.val)
    (ha : ∀ i : ↥S, ⇑(L (a i)) =ᵐ[μ] patchProfile ν p Δ P d' z b' c' χ i.val)
    (hD : D.Nonempty)
    (hsupp : ∀ᵐ x ∂volume.restrict (patchImage w r x₀ 0 (patchMap z b c φ)),
      evenSite (r*M) x ∈ D) :
    Probe.LocalReports ν (profileCost 2 (8 * Real.sqrt K)) J (w/r)
      (patchImage w r x₀ 0 (patchMap z b c φ)) (r*M) (r*M) (boxArray D v) (boxArray D a) := by
  have hr' := h.scale.width.trans_le hr
  have hR := mul_pos hr' hM
  refine ⟨hD,hsupp,h.image_diameter_ae hr 0 (by linarith),
    orthogonal_boxArray D (patchProfile_orthogonal hv),
    orthogonal_boxArray D (patchProfile_orthogonal ha),?_,
    hreg.interactions hreg' D hr' hL hu hu' hv ha⟩
  have hmodel := hreg.localCells D hr' hf hlo hhi hu hd hv
  have hinput := hreg'.localCells D hr' hf hlo hhi hu' hd' ha
  filter_upwards [h.image_ae hr 0] with x hx
  intro hi
  have hclose : ‖x - r⁻¹ • patchMap z b c φ x₀‖ ≤ 4 * (w/r) := by
    simpa only [dist_eq_norm,scaledMap,smul_zero,add_zero,sub_zero,mul_div_assoc] using
      (mem_ball.mp (h.image_subset hr 0 hx)).le
  rw [← patchProfile_cost hr' K]
  exact hmodel.siteDose hinput hR hs hm (by positivity) (by positivity) hcenter
    hclose (j := ⟨evenSite (r*M) x,hi⟩) (evenSite_close hR x)

end UniqueCFT.Observation.Deformation
end
