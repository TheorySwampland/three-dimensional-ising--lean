import UniqueCFT.Entropy.SSA

open UniqueCFT.Entropy Matrix
universe u

#print axioms entropy_reindex
#print axioms entropy_nonneg
#print axioms entropy_le_log_card
#print axioms strong_subadditivity
#print axioms subadditivity

example : ∀ {α β γ : Type u} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {A : Matrix (α × β × γ) (α × β × γ) ℝ},
    A.PosSemidef →
      entropy A + entropy (traceRight (traceLeft A)) ≤
      entropy (traceRight (Matrix.reindex (Equiv.prodAssoc α β γ).symm
        (Equiv.prodAssoc α β γ).symm A)) + entropy (traceLeft A) :=
  @strong_subadditivity

example : ∀ {α β : Type u} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix (α × β) (α × β) ℝ}, A.PosSemidef → A.trace = 1 →
      entropy A ≤ entropy (traceRight A) + entropy (traceLeft A) :=
  @subadditivity
