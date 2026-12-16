module

public import UniqueCFT.Entropy.Kosaki.Moving
public import UniqueCFT.Entropy.Kosaki.PhysicalLimit
public import UniqueCFT.Entropy.Kosaki.TrialLimit

/-! From a two-copy realization and localization of weakly converging
tests to the outer entropy comparison. The ambient real Hilbert space
of the two copies is independent of the complex vacuum representation
used for the limiting trial values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap Fiber PulseWord.Algebra
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (B n)] [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}
    {r : (E →L[ℝ] E) →ₗ[ℝ] ℝ} {v : E} {Ω : H} {P Q : VonNeumannAlgebra H}

/-- A weak limit must have a physical linear pairing and admit comparisons
against strong words. Its three scalar data must be realized in the outer
trial closure. These conditions involve only already convergent tests. -/
def LocalizedTests (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n))
    (r : (E →L[ℝ] E) →ₗ[ℝ] ℝ) (v : E) (Ω : H) (P Q : VonNeumannAlgebra H) : Prop :=
  ∀ (T : ∀ n, Matrix (U n × V n) (U n × V n) ℝ),
    (∃ K : ℝ, ∀ n, ‖T n‖ ≤ K) → ∀ (k : ℕ → ℕ), StrictMono k → ∀ x : E →L[ℝ] E,
    let S := StrongApproximation (fun n => J (k n))
    let X := fun n => act (B (k n) × C (k n)) (T (k n))
    WeakPairing S X x →
    DensityRecovery (fun n => M (k n)) S x (r x) ∧
      JointRecovery S (fun n => (M (k n)).p) (fun n => (M (k n)).joint) X x r ∧
      TrialClosure Ω P Q (r x) (r ((adjoint x).comp x)) (‖adjoint x v‖ ^ 2)

/-- The localization input does not need to supply subsequences, norm
bounds for lifted tests, convergence of the two squares, or a recovery
assumption on arbitrary matrix sequences. -/
theorem OuterTrials.of_twoCopy [TopologicalSpace.SeparableSpace E]
    (hρ : ∀ n, (ρ n).trace = 1)
    (hJ : ∀ n, ‖J n‖ ≤ 1)
    (hiso : ∀ a b, Tendsto (fun n => ⟪J n a, J n b⟫) atTop (𝓝 ⟪a, b⟫))
    (hv : StrongApproximation J (fun n => (M n).vacuum) v)
    (hr : ∀ A, r (adjoint A) = r A) (h : LocalizedTests M J r v Ω P Q) :
    OuterTrials ρ Ω P Q := by
  intro T hT φ hφ
  obtain ⟨K, hK⟩ := hT
  have hb (n : ℕ) : ‖act (B (φ n) × C (φ n)) (T (φ n))‖ ≤ K :=
    (act_norm_le _ _).trans (hK (φ n))
  obtain ⟨ψ, x, hψ, _, hx⟩ := extract_weak_pairing
    (J := fun n => J (φ n)) (X := fun n => act (B (φ n) × C (φ n)) (T (φ n)))
    (fun n => hJ (φ n)) hb
  let k := φ ∘ ψ
  have hk := hφ.comp hψ
  obtain ⟨hg, hj, hc⟩ := h T ⟨K, hK⟩ k hk x hx
  have hv' : StrongApproximation (fun n => J (k n)) (fun n => (M (k n)).vacuum) v :=
    (show Tendsto _ _ _ from hv).comp hk.tendsto_atTop
  have hl := WeakTestLimit.of_twoCopy (M := fun n => M (k n)) (T := fun n => T (k n))
    (fun n => hρ (k n)) hx
    (StrongApproximation.pair (fun n => hJ (k n))
      (fun a b => (hiso a b).comp hk.tendsto_atTop))
    hr hg hj hv' ⟨_, StrongApproximation.self _ _⟩
  exact ⟨ψ, hψ, _, _, _, ⟨hl.linear, hl.domain, hl.range⟩, hc⟩

end UniqueCFT.Entropy.Kosaki
end
