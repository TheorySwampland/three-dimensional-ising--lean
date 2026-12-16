module

public import UniqueCFT.Conformal.FiniteChain.Average
public import UniqueCFT.Conformal.FiniteChain.PanelLog
public import UniqueCFT.Entropy.FiniteChain.Chain

/-! The finite-side mutual information chain rule for an arbitrary
commuting algebra. The support can enlarge at both averaging steps.
The proof uses only the forward matrix units of the three-state panel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open UniqueCFT.Modular FiniteChain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H}

/-- The two nested normalized matrix averages give an exact relative
entropy sum. The middle row is evaluated using its tracial matrix
factor, whose action commutes with the modular transport. -/
theorem relativeChain (hΩ : ‖Ω‖ = 1) : RelativeChain Ω := by
  intro A B N m n e f hm hn _ hb hab
  dsimp only
  intro hi hj hk
  obtain ⟨r, a, h₀, h₁, h₂⟩ := Panel.exists_averaged Ω e f hm hn hb hab
  obtain ⟨c⟩ := nonempty_corner (r.algebra N) r.vacuum
  have hu : expect Ω 1 = 1 := by
    rw [expect_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hu₀ : (r.row 0).form 1 = 1 := by rw [h₀, hu]
  have hu₁ : (r.row 1).form 1 = 1 := by
    rw [h₁]
    change expect Ω (f.erase 1) = 1
    rw [f.erase_one hn, hu]
  have he := r.relative_add N c _ _ _ (Panel.edge_val c a.first)
    (Panel.edge_val c a.second) (Panel.edge_val c (a.first.trans a.second))
    (Panel.moving c) (Panel.moving_motion c a.first)
    (Panel.moving_isometry c a.first a.second) (a.moving_inner c) hu₀ hu₁
  rw [h₀, h₁, h₂] at he
  exact he hi hj hk

/-- No approximation hypothesis is required for the third algebra. -/
theorem finiteChain (hΩ : ‖Ω‖ = 1) : FiniteChain Ω :=
  finiteChain_of_relative hΩ (relativeChain hΩ)

end UniqueCFT.Entropy.PulseWord.Algebra
end
