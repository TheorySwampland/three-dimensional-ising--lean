module

public import UniqueCFT.Conformal.Deformation.Cover
public import UniqueCFT.Conformal.Probe.Quiet

/-! Interior silence after extending an observation array. The ambient
box may be selected independently at every mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {V : Set (Point 2)} {A : ℝ}

section One

variable {R τ : ℝ} {E : Type*} [NormedAddCommGroup E]
    {S D : Finset Site} {v : ↥S → E}

theorem boxArray_quiet (hτ : 0 < τ)
    (hs : ∀ i : ↥S, latticePoint R⁻¹ i.val ∈ Probe.buffer V τ → v i = 0)
    (hD : ∀ i : Site, latticePoint R⁻¹ i ∈ V → i ∈ D) :
    Probe.Quiet V τ R (Spin.boxArray D v) :=
  ⟨fun i hi => hD i (Probe.buffer_subset hτ hi), boxArray_silent D hs⟩

theorem eventually_boxArray_quiet (hR : 0 < R) (hV : V ⊆ Metric.closedBall 0 A)
    (hτ : 0 < τ) (hs : ∀ i : ↥S, latticePoint R⁻¹ i.val ∈ Probe.buffer V τ → v i = 0) :
    ∀ᶠ m : ℕ in atTop, Probe.Quiet V τ R (Spin.boxArray (box m) v) :=
  (eventually_cover hR hV).mono fun _ hD => boxArray_quiet hτ hs hD

end One

/-- The dimension of the report space can vary with the mesh. -/
theorem eventually_boxArray_quiet_seq {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    {S D : ℕ → Finset Site} {R : ℕ → ℝ} {a : ∀ n, ↥(S n) → E n}
    (hs : ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop, ∀ i : ↥(S n),
      latticePoint (R n)⁻¹ i.val ∈ Probe.buffer V τ → a n i = 0)
    (hD : ∀ᶠ n in atTop, ∀ i : Site, latticePoint (R n)⁻¹ i ∈ V → i ∈ D n) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop, Probe.Quiet V τ (R n) (Spin.boxArray (D n) (a n)) := by
  intro τ hτ
  filter_upwards [hs τ hτ, hD] with n hon hcov
  exact boxArray_quiet hτ hon hcov

/-- Enlarge an ambient box at each mesh while retaining any eventual
finite-volume estimate already established at that mesh. -/
theorem choose_cover_boxes {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hV : V ⊆ Metric.closedBall 0 A)
    (S : ℕ → Finset Site) {Q : ℕ → ℕ → Prop} (hQ : ∀ n, ∀ᶠ m in atTop, Q n m) :
    ∃ m : ℕ → ℕ, ∀ n, Q n (m n) ∧ S n ⊆ box (m n) ∧
      (∀ i : Site, latticePoint (R n)⁻¹ i ∈ V → i ∈ box (m n)) ∧
      (∀ x ∈ V, Overlap.evenSite (R n) x ∈ box (m n)) := by
  have h (n : ℕ) := ((hQ n).and ((eventually_subset_box (S n)).and
    ((eventually_cover (hR n) hV).and (eventually_cover_even (hR n) hV)))).exists
  exact ⟨fun n => (h n).choose, fun n => (h n).choose_spec⟩

end UniqueCFT.Observation.Deformation
end
