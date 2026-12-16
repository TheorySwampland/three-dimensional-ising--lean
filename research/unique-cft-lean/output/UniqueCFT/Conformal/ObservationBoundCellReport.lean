module

public import UniqueCFT.Conformal.ObservationBoundCell
public import UniqueCFT.Conformal.Probe.Reports

/-! Combining independent spatial representations in a common report
space. The measure of the observation and the test measure of the moment
kernel need not coincide. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory QFTInfra.Foundation Sampling Overlap
open QFTModel.Ising3D hiding latticePoint
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ ρ : Measure (Point 2)} {U : Set (Point 2)} {D I : Finset Site}
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v : ↥D → E} {a : ↥I → E}
    {ν : CriticalState} {p : NormalizationTest} {Δ r M R T C B H K l τ : ℝ}
    {P : Grid M⁻¹} {A : Point 2 → ℝ} {F : Point 2 → Point 2}

/-- Spatial estimates for one array, before choosing its companion. -/
structure CellBound (ν : CriticalState) (C B R : ℝ) (U : Set (Point 2))
    (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : ↥D → E) : Prop where
  orthogonal : Signal.Orthogonal v
  dose : ∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R
  chart : ∃ f : Point 2 → Point 2, CellSupport μ U f R (fun i => ⇑(L (v i))) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ B * ‖f y - f x‖) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖f y - f x‖ ≤ B * ‖y - x‖)

theorem CellVectors.bound (h : CellVectors ν p Δ r P A F L v)
    (hr : 0 < r) (hM : 0 < M) (hm : μ ≤ volume)
    (hf : doseFactor ν p Δ r M⁻¹ ≤ K) (hA : ∀ᵐ x ∂μ, |A x| ≤ H)
    (hU : ∀ᵐ x ∂μ, A x ≠ 0 → x ∈ U) (hB : 0 ≤ B)
    (hF : ∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ B * ‖r⁻¹ • F y - r⁻¹ • F x‖)
    (hF' : ∀ x ∈ U, ∀ y ∈ U, ‖r⁻¹ • F y - r⁻¹ • F x‖ ≤ B * ‖y - x‖) :
    CellBound ν (profileCost B (H * Real.sqrt K)) B (r*M) U L v := by
  refine ⟨h.orthogonal,h.dose hr hM hm hf hA hU hB hF,fun x => r⁻¹ • F x,?_,hF,hF'⟩
  intro i
  filter_upwards [h i,cellProfile_support ν p Δ P F D hr hU i] with x hi hx
  rwa [hi]

theorem CellBound.interaction (h : CellBound ν C B R U L v) (h' : CellBound ν C B T U L a)
    (hB : 0 ≤ B) (hl : 2 + 4 * (B * B) ≤ l) {u : ℝ} (hu : 0 < u)
    (hR : 1 ≤ u * R) (hT : 1 ≤ u * T) :
    InteractionRange v a (u*R) (l*(u*T)) := by
  obtain ⟨f,hf,hf',_⟩ := h.chart
  obtain ⟨g,hg,_,hg'⟩ := h'.chart
  have hc : CommonCell v a U f g R T :=
    hf.common hg (E := L) (fun _ => .rfl) (fun _ => .rfl)
  apply hc.interactionRange (mul_nonneg hB hB) _ hl hu hR hT
  intro x hx y hy
  rw [mul_assoc]
  exact (hg' x hx y hy).trans (mul_le_mul_of_nonneg_left (hf' x hx y hy) hB)

theorem CellBound.reports (h : CellBound ν C B R U L v) (h' : CellBound ν C B T U L a)
    (hB : 0 ≤ B) (hl : 2 + 4 * (B * B) ≤ l) (hτ : 0 < τ)
    (hR : 1 ≤ τ * R) (hT : 1 ≤ τ * T) {s : Point 2 → ↥D} (hs : Measurable s)
    (hs' : ∀ᵐ x ∂ρ, ‖latticePoint R⁻¹ (s x).val - x‖ ≤ R⁻¹) :
    Probe.Reports ν C l τ R T ρ v a s := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hR) hτ.le
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hT) hτ.le
  refine ⟨hR,hT,h.orthogonal,h'.orthogonal,h.dose,h'.dose,?_,hs,hs'⟩
  intro u hu _
  exact h.interaction h' hB hl (hτ.trans_le hu)
    (hR.trans (mul_le_mul_of_nonneg_right hu hp.le))
    (hT.trans (mul_le_mul_of_nonneg_right hu hp'.le))

end UniqueCFT.Observation.Spin
end
