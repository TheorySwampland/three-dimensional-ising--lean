module

public import UniqueCFT.Entropy.MatrixEventual

/-!
# Localizing the two variational comparisons to subsequences

The inner trial and the outer localization may use different further
subsequences. Recovery of the lower bound on a further subsequence of
every subsequence gives an eventual choice of test at each index.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Matrix Mutual
open scoped Matrix.Norms.L2Operator

variable {I J : ℕ → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {G : ℝ → ℝ}

theorem InnerComparison.of_subsequence
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      InnerComparison (fun n => ρ (φ (ψ n))) G) :
    InnerComparison ρ G := by
  classical
  intro t ht η hη
  let test (n : ℕ) (X : Matrix (I n × J n) (I n × J n) ℝ) : Prop :=
    G t - η ≤ objective (ρ n) (product (ρ n)) t X
  have he : ∀ᶠ n in atTop, ∃ X, test n X := by
    by_contra hn
    obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    obtain ⟨ψ, _, hi⟩ := h φ hφ
    obtain ⟨Y, hy⟩ := hi t ht η hη
    obtain ⟨n, hY⟩ := hy.exists
    exact hb (ψ n) ⟨Y n, hY⟩
  exact ⟨fun n => Classical.epsilon (test n), he.mono fun _ hn => Classical.epsilon_spec hn⟩

variable [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]

theorem OuterComparison.of_subsequence
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      OuterComparison (fun n => ρ (φ (ψ n))) G) :
    OuterComparison ρ G := by
  intro t ht X hX η hη
  by_contra hn
  obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ, _, ho⟩ := h φ hφ
  obtain ⟨M, hm⟩ := hX
  obtain ⟨n, hY⟩ := (ho t ht (fun n => X (φ (ψ n)))
    ⟨M, fun _ => hm _⟩ η hη).exists
  exact hb (ψ n) hY

end UniqueCFT.Entropy.Kosaki
end
