module

public import UniqueCFT.Entropy.MatrixExterior

/-!
# Exterior test words with a classical boundary

Strong approximations on the spectators, parametrized by the retained
classical spins, suffice for localization. Their adjoints are obtained
by transposing the spectator matrices.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix Filter ContinuousLinearMap Fiber Mutual

variable {I J S T L R B C : ℕ → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (R n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : ∀ n, E →L[ℝ] DoubleSpace (I n) (J n) (B n) (C n)}
    {W : Set (E →L[ℝ] E)}

theorem ExteriorWordsOn.of_record (e : ∀ n, I n ≃ S n × L n) (f : ∀ n, J n ≃ T n × R n)
    (h : ∀ y ∈ W, ∃ Y : ∀ n, L n × R n → Matrix (B n × C n) (B n × C n) ℝ,
      StrongAction (StrongApproximation K)
        (fun n => exterior (fun i => (regroup (e n) (f n) i).2) (Y n)) y ∧
      StrongAction (StrongApproximation K)
        (fun n => exterior (fun i => (regroup (e n) (f n) i).2) (fun l => (Y n l)ᵀ))
        (adjoint y)) :
    ExteriorWordsOn K W (fun n X => readPair (e n) (f n) X = X) := by
  intro y hy
  obtain ⟨Y, hY, hY'⟩ := h y hy
  refine ⟨fun n => exterior (fun i => (regroup (e n) (f n) i).2) (Y n), hY, ?_, ?_⟩
  · simp only [exterior_adjoint]
    exact hY'
  · exact Eventually.of_forall fun n _ hX => exterior_commute_readOn
      (regroup (e n) (f n)) (Y n) hX

end UniqueCFT.Entropy.Kosaki
end
