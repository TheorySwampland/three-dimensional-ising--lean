module

public import UniqueCFT.Entropy.Kosaki.Transfer

/-! Transport of exterior words to another chart. Only the retained
matrices have to come from a test in the original chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap Fiber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section

variable {H H' : ℕ → Type*}
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)] [∀ n, CompleteSpace (H n)]
    [∀ n, NormedAddCommGroup (H' n)] [∀ n, InnerProductSpace ℝ (H' n)] [∀ n, CompleteSpace (H' n)]
    {J : ∀ n, E →L[ℝ] H n} {J' : ∀ n, E →L[ℝ] H' n}
    {Y : ∀ n, H n →L[ℝ] H n} {y : E →L[ℝ] E}

theorem StrongAction.transport (h : StrongAction (StrongApproximation J) Y y)
    (e : ∀ n, H n ≃ₗᵢ[ℝ] H' n) (he : ∀ n x, e n (J n x) = J' n x) :
    StrongAction (StrongApproximation J') (fun n => (e n).conjStarAlgEquiv (Y n)) y := by
  obtain ⟨K,hK⟩ := h.bounded
  apply StrongAction.of_comparison (K := K)
  · intro n
    apply opNorm_le_bound _ ((norm_nonneg _).trans (hK n))
    intro v
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map]
    exact ((Y n).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hK n) (norm_nonneg _)).trans_eq
        (by rw [LinearIsometryEquiv.norm_map]))
  intro x
  have ht := h.act _ _ (StrongApproximation.self J x)
  unfold StrongApproximation at ht ⊢
  refine ht.congr fun n => ?_
  dsimp only
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← he, ← he,
    LinearIsometryEquiv.symm_apply_apply, ← map_sub, LinearIsometryEquiv.norm_map]

end

variable [CompleteSpace E]
    {U V B C U' V' B' C' : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)] [∀ n, Fintype (B n)] [∀ n, Fintype (C n)]
    [∀ n, Fintype (U' n)] [∀ n, Fintype (V' n)] [∀ n, Fintype (B' n)] [∀ n, Fintype (C' n)]
    [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    [∀ n, DecidableEq (U' n)] [∀ n, DecidableEq (V' n)]
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}
    {J' : ∀ n, E →L[ℝ] DoubleSpace (U' n) (V' n) (B' n) (C' n)}
    {W : Set (E →L[ℝ] E)}
    {Keep : ∀ n, Matrix (U' n × V' n) (U' n × V' n) ℝ → Prop}

theorem ExteriorWords.transport (h : ExteriorWords J W)
    (e : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) ≃ₗᵢ[ℝ]
      DoubleSpace (U' n) (V' n) (B' n) (C' n))
    (he : ∀ n x, e n (J n x) = J' n x)
    (ht : ∀ n T, Keep n T → ∃ X, ∀ v,
      e n (act (B n × C n) X v) = act (B' n × C' n) T (e n v)) :
    ExteriorWordsOn J' W Keep := by
  intro y hy
  obtain ⟨Y,ha,hb,hc⟩ := h y hy
  refine ⟨_,ha.transport e he,?_,?_⟩
  · have he' : (fun n => adjoint ((e n).conjStarAlgEquiv (Y n))) =
        fun n => (e n).conjStarAlgEquiv (adjoint (Y n)) := by
      funext n
      rw [← star_eq_adjoint, ← star_eq_adjoint, map_star]
    rw [he']
    exact hb.transport e he
  filter_upwards [hc] with n hn
  intro T hT
  obtain ⟨X,hX⟩ := ht n T hT
  have he' : (e n).conjStarAlgEquiv (act (B n × C n) X) = act (B' n × C' n) T := by
    apply ContinuousLinearMap.ext
    intro v
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hX,
      LinearIsometryEquiv.apply_symm_apply]
  rw [← he']
  exact (hn X).map (e n).conjStarAlgEquiv

end UniqueCFT.Entropy.Kosaki
end
