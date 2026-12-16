module

public import UniqueCFT.Lattice.Strip.Window.Box
public import UniqueCFT.Lattice.Strip.Window.Alignment
public import UniqueCFT.Lattice.Mutual.Ising
import Mathlib.Tactic.Positivity

/-! A common realization on the infinite critical spin field.

Restrict the critical plane law to a finite enclosing record and use
its square-root state. This differs from the finite Gibbs law. The two
limits agree on each fixed pair. Taking both enclosing volumes large
enough transfers bounded tests, without comparing whole spin
configurations or assuming a convergence rate uniform in the pair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Mutual Kosaki QFTModel.Ising3D

/-- Joint density built using the marginal of the infinite critical
plane law on the finite volume `U`. -/
def Pair.restricted (p : Pair) (ν : CriticalState) (U : Finset PlaneSite) :=
  finiteJoint (planeLaw ν) U p.disjoint

theorem Pair.tendsto_restricted (p : Pair) (ν : CriticalState) :
    Tendsto (p.restricted ν) atTop (𝓝 (localJoint (planeLaw ν) p.disjoint)) := by
  let e := split p.disjoint rfl
  have hc : Continuous (fun M : Matrix (Pattern (p.first ∪ p.second))
      (Pattern (p.first ∪ p.second)) ℝ => Matrix.reindex e e M) :=
    continuous_id.matrix_reindex e e
  exact (hc.tendsto _).comp (tendsto_reduction (planeLaw ν) _)

theorem Pair.tendsto_deviation (p : Pair) (ν : CriticalState) :
    Tendsto (fun w : Finset PlaneSite × ℕ =>
      deviation (p.restricted ν w.1) (p.joint w.2)) atTop (𝓝 0) := by
  rw [← prod_atTop_atTop_eq]
  exact StripWindow.tendsto_deviation ((p.tendsto_restricted ν).comp tendsto_fst)
    ((tendsto_planeBoxJoint ν p.disjoint).comp tendsto_snd)

/-- Choose the finite critical record first. The size of the comparison
Gibbs box remains free above any prescribed threshold. -/
theorem align_boxes (ν : CriticalState) (P : ℕ → Pair) (b : ℕ → ℕ) :
    ∃ u : ℕ → Finset PlaneSite, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ U : ℕ → Finset PlaneSite, (∀ n, u (ψ n) ⊆ U n) →
      ∃ m : ℕ → ℕ, (∀ n, b (ψ n) ≤ m n) ∧
        Aligned (fun n => (P (ψ n)).restricted ν (U n)) (fun n => (P (ψ n)).joint (m n)) := by
  have h (n : ℕ) : ∀ᶠ w : Finset PlaneSite × ℕ in atTop,
      deviation ((P n).restricted ν w.1) ((P n).joint w.2) < 1 / ((n : ℝ) + 1) :=
    ((P n).tendsto_deviation ν).eventually_lt_const (by positivity)
  choose a ha using fun n => eventually_atTop.mp (h n)
  refine ⟨fun n => (a n).1, ?_⟩
  intro ψ hψ U hU
  let m := fun n => max (b (ψ n)) (a (ψ n)).2
  refine ⟨m, fun n => le_max_left _ _, ?_⟩
  unfold Aligned
  refine squeeze_zero (fun _ => deviation_nonneg _ _) ?_
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop)
  exact fun n => (ha (ψ n) (U n, m n) ⟨hU n, le_max_right _ _⟩).le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H} {P : ℕ → Pair}

/-- Strong recovery on finite restrictions of the common spin field. -/
theorem Recovers.of_restrictions (ν : CriticalState)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ u : ℕ → Finset PlaneSite,
      ∃ (ψ : ℕ → ℕ) (U : ℕ → Finset PlaneSite), StrictMono ψ ∧ (∀ n, u (ψ n) ⊆ U n) ∧
        RecoversBounded (fun n => (P (φ (ψ n))).restricted ν (U n)) Ω A B) :
    Recovers P Ω A B := by
  intro φ hφ b
  obtain ⟨u, hu⟩ := align_boxes ν (P ∘ φ) b
  obtain ⟨ψ, U, hψ, hU, ht⟩ := h φ hφ u
  obtain ⟨m, hm, he⟩ := hu ψ hψ U hU
  exact ⟨ψ, m, hψ, hm, he.inner ht⟩

/-- Weak localization on finite restrictions of the common spin field. -/
theorem Locates.of_restrictions (ν : CriticalState)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ u : ℕ → Finset PlaneSite,
      ∃ (ψ : ℕ → ℕ) (U : ℕ → Finset PlaneSite), StrictMono ψ ∧ (∀ n, u (ψ n) ⊆ U n) ∧
        OuterTrials (fun n => (P (φ (ψ n))).restricted ν (U n)) Ω A B) :
    Locates P Ω A B := by
  intro φ hφ b
  obtain ⟨u, hu⟩ := align_boxes ν (P ∘ φ) b
  obtain ⟨ψ, U, hψ, hU, ht⟩ := h φ hφ u
  obtain ⟨m, hm, he⟩ := hu ψ hψ U hU
  exact ⟨ψ, m, hψ, hm, he.outer ht⟩

end UniqueCFT.StripWindow
end
