module

public import UniqueCFT.Lattice.Strip.Window.Word
public import UniqueCFT.Lattice.Strip.Window.Fixed

/-! Fixed rectangles from the common coupling of two critical spin fields.

The Hilbert input consists of scalar L² recovery on finite records,
strong interior comparison words, and the exterior word and commutant
conditions. No convergence of matrix entropies or of infinite-window
information is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Sweep QFTModel.Ising3D

variable {α : Type*} [MeasurableSpace α]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A cofinal choice of real spin tables and strong word comparisons. -/
def InteriorWords (ν : CriticalState) (P : ℕ → Pair) (μ : Measure α) [IsFiniteMeasure μ]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ u : ℕ → Finset PlaneSite,
    ∃ (ψ : ℕ → ℕ) (L : Realization (P ∘ φ ∘ ψ) ν μ E), StrictMono ψ ∧
      (∀ n, u (ψ n) ⊆ (L.buffer n).volume) ∧ L.Interior Ω A B

/-- The cofinal exterior comparison only involves strong words for
elements commuting with the exterior tests. -/
def ExteriorWords (ν : CriticalState) (P : ℕ → Pair) (μ : Measure α) [IsFiniteMeasure μ]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ u : ℕ → Finset PlaneSite,
    ∃ (ψ : ℕ → ℕ) (L : Realization (P ∘ φ ∘ ψ) ν μ E), StrictMono ψ ∧
      (∀ n, u (ψ n) ⊆ (L.buffer n).volume) ∧ L.Exterior Ω A B

/-- A common set of geometric and operator hypotheses for both
one-sided transfers. The exterior observations can be made strictly
beyond the windows being sampled. -/
structure PhysicalWindows (ν : CriticalState) (μ : Measure α) [IsFiniteMeasure μ]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (K : ℕ → ℝ) : Prop where
  unit : ‖Ω‖ = 1
  interior : ∀ (ω : Circle × ℂ), ω.2 ∈ cell → ∀ {p q : Panels}, p.Inside q →
    InteriorWords ν (fun n => q.sample ω (K n)) μ E Ω (M (p.left ω.1)) (M (p.right ω.1))
  exterior : ∀ (ω : Circle × ℂ), ω.2 ∈ cell → ∀ {p q : Panels}, p.Inside q →
    ExteriorWords ν (fun n => p.sample ω (K n)) μ E Ω (M (q.left ω.1)) (M (q.right ω.1))

variable {μ : Measure α} [IsFiniteMeasure μ] {ν : CriticalState}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : H} {A B : VonNeumannAlgebra H} {P : ℕ → Pair}
    {M : Set ℂ → VonNeumannAlgebra H} {N K : ℕ → ℝ} {J : ℝ → ℝ → ℝ → ℝ}

theorem InteriorWords.recovery (h : InteriorWords ν P μ E Ω A B) :
    Recovers P Ω A B := by
  apply Recovers.of_restrictions ν
  intro φ hφ u
  obtain ⟨ψ, L, hψ, hu, hi⟩ := h φ hφ u
  exact ⟨ψ, fun n => (L.buffer n).volume, hψ, hu, L.interior_trials hi⟩

theorem ExteriorWords.localization (h : ExteriorWords ν P μ E Ω A B) :
    Locates P Ω A B := by
  apply Locates.of_restrictions ν
  intro φ hφ u
  obtain ⟨ψ, L, hψ, hu, ho⟩ := h φ hφ u
  exact ⟨ψ, fun n => (L.buffer n).volume, hψ, hu, L.exterior_trials ho⟩

theorem PhysicalWindows.trials (h : PhysicalWindows ν μ E Ω M K) : Trials Ω M K where
  unit := h.unit
  inner ω hω _ _ hpq := (h.interior ω hω hpq).recovery
  outer ω hω _ _ hpq := (h.exterior ω hω hpq).localization

theorem PhysicalWindows.fixedRectangles (h : PhysicalWindows ν μ E Ω M K)
    (hm : Matched N K) (hv : Values Ω M J) : FixedRectangles (planeEntropy ν) J N :=
  h.trials.fixedRectangles ν hm hv

end UniqueCFT.StripWindow
end
