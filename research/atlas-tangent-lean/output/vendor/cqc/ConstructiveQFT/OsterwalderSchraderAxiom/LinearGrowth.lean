module

public import ConstructiveQFT.OsterwalderSchraderAxiom.ScalarField

/-!
# Linear growth of Schwinger distributions

Osterwalder and Schrader, *Axioms for Euclidean Green's Functions II*, equations
(2.1) and (4.1), bound the joint-test seminorm at a derivative order linear in
the number of insertions. This module uses the coordinates of `Config d n` directly.
-/

@[expose] public section

namespace ConstructiveQFT.OsterwalderSchraderAxiom

open scoped BigOperators
noncomputable section

/-- OS II (2.1). Take the supremum over configurations and coordinate derivatives
of total order at most p, with the Euclidean weight (1 + |x|²)^(p/2). Coordinates
are indexed jointly by the insertion and the spacetime coordinate. -/
def growthSeminorm {d n : ℕ} (p : ℕ) (f : Test d n) : ℝ :=
  sSup {v | ∃ (x : Config d n) (k : ℕ), k ≤ p ∧
    ∃ dir : Fin k → Fin n × Fin (d + 1),
      v = Real.sqrt (1 + ∑ i, ∑ j, x i j ^ 2) ^ p *
        ‖iteratedFDeriv ℝ k (f : Config d n → ℂ) x
          (fun a => Pi.single (dir a).1 (Pi.single (dir a).2 1))‖}

/-- The positive-arity estimate in OS II (4.1). One derivative-order rate and
one factorial bound work for all arities and all joint tests flat at coincidences.
The zero-point normalization belongs to `OsterwalderSchraderFamily.normalized`. -/
def LinearGrowth {d : ℕ} (S : SchwingerFamily d) : Prop :=
  ∃ (s : ℕ) (A γ : ℝ), 0 < s ∧ 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ f : ZeroTest d n,
    ‖S n f‖ ≤ A * (n.factorial : ℝ) ^ γ * growthSeminorm (n * s) f.val

end
end ConstructiveQFT.OsterwalderSchraderAxiom
