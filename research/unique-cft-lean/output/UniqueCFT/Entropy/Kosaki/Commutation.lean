module

public import UniqueCFT.Entropy.Kosaki.Moving
public import Mathlib.Algebra.Group.Center

/-! Localization by exterior commutation. A weak sequence commuting
eventually with a strongly approximating exterior word and its adjoint
has a limit in the commutant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    {J : ∀ n, E →L[ℝ] H n} {X Y : ∀ n, H n →L[ℝ] H n} {x y : E →L[ℝ] E}
    {k : ℕ → ℕ}

theorem StrongApproximation.subsequence {u : ∀ n, H n} {a : E}
    (h : StrongApproximation J u a) (hk : StrictMono k) :
    StrongApproximation (fun n => J (k n)) (fun n => u (k n)) a :=
  (show Tendsto _ _ _ from h).comp hk.tendsto_atTop

/-- For bounded words it suffices to test their action on the given
comparison vectors, including when passing to a subsequence. -/
theorem StrongAction.of_comparison {K : ℝ} (hb : ∀ n, ‖Y n‖ ≤ K)
    (h : ∀ a, StrongApproximation J (fun n => Y n (J n a)) (y a)) :
    StrongAction (StrongApproximation J) Y y := by
  refine ⟨⟨K, hb⟩, ?_⟩
  intro u a hu
  have ha := h a
  unfold StrongApproximation at hu ha ⊢
  have ht := (hu.const_mul K).add ha
  rw [mul_zero, zero_add] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Y n (J n a)) _).trans
  rw [← map_sub]
  exact add_le_add (((Y n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))) le_rfl

theorem StrongAction.subsequence (h : StrongAction (StrongApproximation J) Y y)
    (hk : StrictMono k) :
    StrongAction (StrongApproximation (fun n => J (k n))) (fun n => Y (k n)) y := by
  obtain ⟨K, hK⟩ := h.bounded
  exact of_comparison (fun n => hK (k n))
    (fun a => (h.act _ _ (StrongApproximation.self J a)).subsequence hk)

variable [CompleteSpace E] [∀ n, CompleteSpace (H n)]

theorem WeakPairing.commutes (hx : WeakPairing (StrongApproximation J) X x)
    (hy : StrongAction (StrongApproximation J) Y y)
    (ha : StrongAction (StrongApproximation J) (fun n => adjoint (Y n)) (adjoint y))
    (hc : ∀ᶠ n in atTop, Commute (Y n) (X n)) : Commute y x := by
  have hl := hx.adjoint_left ha
  simp only [adjoint_adjoint] at hl
  have hr := hx.comp_right hy
  change y.comp x = x.comp y
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℝ
  intro a
  have h₁ := hl.pair _ _ _ _ (StrongApproximation.self J a) (StrongApproximation.self J b)
  have h₂ := hr.pair _ _ _ _ (StrongApproximation.self J a) (StrongApproximation.self J b)
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [hc] with n hn
  change ⟪J n a, (Y n * X n) (J n b)⟫ = ⟪J n a, (X n * Y n) (J n b)⟫
  rw [hn.eq]

/-- Only words generating the exterior need to be tested. -/
theorem WeakPairing.mem_centralizer (hx : WeakPairing (StrongApproximation J) X x)
    {W : Set (E →L[ℝ] E)}
    (h : ∀ y ∈ W, ∃ Y : ∀ n, H n →L[ℝ] H n,
      StrongAction (StrongApproximation J) Y y ∧
      StrongAction (StrongApproximation J) (fun n => adjoint (Y n)) (adjoint y) ∧
      ∀ᶠ n in atTop, Commute (Y n) (X n)) : x ∈ Set.centralizer W := by
  intro y hy
  obtain ⟨Y, hY, hA, hc⟩ := h y hy
  exact (hx.commutes hY hA hc).eq

end UniqueCFT.Entropy.Kosaki
end
