module

public import UniqueCFT.Entropy.Kosaki.Comparison
public import UniqueCFT.Entropy.MatrixUniform

/-!
# Uniform bounds for comparison matrices

The matrix cutoff preserves the strong action and the adjoint action.
Common Gram approximations recover both of its scalar limits, so the
matrix bound can be chosen independently of the tensor expansion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Comparison

open Entropy.Kosaki Entropy.Kosaki.Fiber Filter ContinuousLinearMap TopologicalSpace
open scoped Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (B n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop}
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}
    {X Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n)}
    {x : E →L[ℝ] E} {q : ℝ}

omit [CompleteSpace E] in
theorem replace (hρ : ∀ n, (ρ n).trace = 1)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M S δ))
    (hb : PreservesBoundary X) (hx : WeakPairing S X x)
    (hc : PreservesBoundary Y) (hy : WeakPairing S Y x)
    (ht : Tendsto (fun n => weightedPair (M n).p (X n) (M n).joint (M n).joint)
      atTop (𝓝 q)) :
    Tendsto (fun n => weightedPair (M n).p (Y n) (M n).joint (M n).joint)
      atTop (𝓝 q) := by
  obtain ⟨K, hK⟩ := hx.bounded
  obtain ⟨L, hL⟩ := hy.bounded
  obtain ⟨r, hr, hu⟩ := GramBound.exists_of_weak hρ hL hc hy ha
  rw [(GramBound.of_tendsto hρ hK hb hx ht).unique hu ha]
  exact hr

variable [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    {T : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}

theorem uniform [SeparableSpace E] (hρ : ∀ n, (ρ n).trace = 1)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M (StrongApproximation J) δ))
    (hJ : ∀ n, ‖J n‖ ≤ 1)
    (hs : ∀ u w b c, StrongApproximation J u b → StrongApproximation J w c →
      Tendsto (fun n => ⟪u n, w n⟫) atTop (𝓝 ⟪b, c⟫))
    (hx : MatrixApproximation (fun n => fiberRepresentation (B n × C n) (U n × V n)) J T x)
    {d K : ℝ} (hK : ‖x‖ < K)
    (hl : Tendsto (fun n => (ρ n * T n).trace) atTop (𝓝 q))
    (hd : Tendsto (fun n => domainPair (ρ n) (T n) (T n)) atTop (𝓝 d)) :
    ∃ Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n),
      (∀ n, ‖Y n‖ ≤ K) ∧ PreservesBoundary Y ∧ StrongAction (StrongApproximation J) Y x ∧
      Tendsto (fun n => weightedPair (M n).p (Y n) (M n).joint (M n).joint) atTop (𝓝 q) ∧
      Tendsto (fun n => weightedPair (M n).p ((adjoint (Y n)).comp (Y n))
        (M n).joint (M n).joint) atTop (𝓝 d) := by
  obtain ⟨P, hP, hp⟩ := hx.uniform_of_lt hJ hK
  have ht := preservesBoundary_act (B := B) (C := C) T
  have hr := preservesBoundary_act (B := B) (C := C) P
  have hX := hx.strong.weak hs
  have hY := hp.strong.weak hs
  refine ⟨_, fun n => (act_norm_le _ _).trans (hP n), hr, hp.strong, ?_, ?_⟩
  · apply replace hρ ha ht hX hr hY
    exact hl.congr fun n => (M n).linear (T n)
  · apply replace hρ ha (ht.adjoint_left ht) (hX.adjoint_left hx.strong)
      (hr.adjoint_left hr) (hY.adjoint_left hp.strong)
    exact hd.congr fun n => (M n).domain (T n)

omit [∀ n, DecidableEq (B n)] in
theorem sum_approximation {ι : Type*} (s : Finset ι)
    (P : ι → ∀ n, Matrix (U n × V n) (U n × V n) ℝ) (y : ι → E →L[ℝ] E)
    (h : ∀ i, MatrixApproximation (fun n => fiberRepresentation (B n × C n) (U n × V n))
      J (P i) (y i)) :
    MatrixApproximation (fun n => fiberRepresentation (B n × C n) (U n × V n))
      J (fun n => ∑ i ∈ s, P i n) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : StrongAction (StrongApproximation J) (fun _ => 0) (0 : E →L[ℝ] E) := by
      refine StrongAction.of_comparison (K := 0) (fun _ => norm_zero.le) ?_
      intro a
      simp [StrongApproximation]
    have he (n : ℕ) : (fiberRepresentation (B n × C n) (U n × V n)).action 0 = 0 :=
      norm_le_zero_iff.mp ((act_norm_le _ _).trans norm_zero.le)
    simp only [Finset.sum_empty]
    constructor
    · simpa only [he] using hz
    · simpa only [he, map_zero] using hz
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end UniqueCFT.StripWindow.Comparison

end
