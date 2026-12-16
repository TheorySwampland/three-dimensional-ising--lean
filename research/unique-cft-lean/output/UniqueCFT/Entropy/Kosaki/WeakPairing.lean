module

public import UniqueCFT.Entropy.Kosaki.GramLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Weak tests between moving Hilbert spaces. The relation specifying
strong convergence of vectors can come from a coupling or from a dense
set of words. It is not necessary to identify the spaces themselves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap
open scoped Topology RealInnerProductSpace

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : (∀ n, H n) → E → Prop}
    {X Y : ∀ n, H n →L[ℝ] H n} {x y : E →L[ℝ] E}

/-- Bounded convergence of all matrix elements on strongly converging
pairs of vector sequences. -/
structure WeakPairing (S : (∀ n, H n) → E → Prop)
    (X : ∀ n, H n →L[ℝ] H n) (x : E →L[ℝ] E) : Prop where
  bounded : ∃ M : ℝ, ∀ n, ‖X n‖ ≤ M
  pair : ∀ u v a b, S u a → S v b → Tendsto (fun n => ⟪u n, X n (v n)⟫) atTop (𝓝 ⟪a, x b⟫)

/-- A strongly approximating comparison word. -/
structure StrongAction (S : (∀ n, H n) → E → Prop)
    (Y : ∀ n, H n →L[ℝ] H n) (y : E →L[ℝ] E) : Prop where
  bounded : ∃ M : ℝ, ∀ n, ‖Y n‖ ≤ M
  act : ∀ u a, S u a → S (fun n => Y n (u n)) (y a)

theorem StrongAction.weak (h : StrongAction S Y y)
    (hp : ∀ u v a b, S u a → S v b → Tendsto (fun n => ⟪u n, v n⟫) atTop (𝓝 ⟪a, b⟫)) :
    WeakPairing S Y y :=
  ⟨h.bounded, fun u v a b hu hv => hp u _ a _ hu (h.act v b hv)⟩

theorem WeakPairing.comp_right (h : WeakPairing S X x) (hy : StrongAction S Y y) :
    WeakPairing S (fun n => (X n).comp (Y n)) (x.comp y) := by
  obtain ⟨M, hM⟩ := h.bounded
  obtain ⟨N, hN⟩ := hy.bounded
  refine ⟨⟨M * N, fun n => ?_⟩, fun u v a b hu hv => h.pair _ _ _ _ hu (hy.act v b hv)⟩
  exact ((X n).opNorm_comp_le (Y n)).trans
    (mul_le_mul (hM n) (hN n) (norm_nonneg _) ((norm_nonneg _).trans (hM n)))

section

variable [∀ n, CompleteSpace (H n)] [CompleteSpace E]

theorem WeakPairing.adjoint_left (h : WeakPairing S X x) (hy : StrongAction S Y y) :
    WeakPairing S (fun n => (adjoint (Y n)).comp (X n)) ((adjoint y).comp x) := by
  obtain ⟨M, hM⟩ := h.bounded
  obtain ⟨N, hN⟩ := hy.bounded
  refine ⟨⟨N * M, fun n => ?_⟩, ?_⟩
  · refine ((adjoint (Y n)).opNorm_comp_le (X n)).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul (hN n) (hM n) (norm_nonneg _) ((norm_nonneg _).trans (hN n))
  · intro u v a b hu hv
    simp only [comp_apply, adjoint_inner_right]
    exact h.pair _ _ _ _ (hy.act u a hu) hv

theorem WeakPairing.adjoint_weak (h : WeakPairing S X x) :
    WeakPairing S (fun n => adjoint (X n)) (adjoint x) := by
  obtain ⟨M, hM⟩ := h.bounded
  refine ⟨⟨M, fun n => by rw [adjoint.norm_map]; exact hM n⟩, ?_⟩
  intro u v a b hu hv
  simp only [adjoint_inner_right, real_inner_comm b (x a)]
  simpa only [real_inner_comm (v _) (X _ (u _))] using h.pair v u b a hv hu

end

variable {B R : ℕ → Type*} [∀ n, Fintype (B n)] [∀ n, Fintype (R n)]
    {p : ∀ n, B n × R n → ℝ} {z : ∀ n, B n × R n → H n} {q : ℝ}

/-- At each accuracy there is a finite separated sum. Its left vectors
and its conditional Gram vectors both converge strongly. All target
information is tested on this finite collection of vectors. -/
def GramRecovery (S : (∀ n, H n) → E → Prop) (p : ∀ n, B n × R n → ℝ)
    (z : ∀ n, B n × R n → H n) (X : ∀ n, H n →L[ℝ] H n) (x : E →L[ℝ] E) (q : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (m : ℕ) (P : ∀ n, B n → H n →ₗ[ℝ] H n)
    (h : ∀ n, Fin m → R n → ℝ) (ξ : ∀ n, Fin m → H n)
    (a : Fin m → E) (b : Fin m → Fin m → E),
      (∀ n i u v, ⟪P n i u, v⟫ = ⟪u, P n i v⟫) ∧
      (∀ n i u, P n i (P n i u) = P n i u) ∧
      (∀ n i u, P n i (X n u) = X n (P n i u)) ∧
      (∀ i, S (fun n => ξ n i) (a i)) ∧
      (∀ i j, S (fun n => gramAction (p n) (P n) (h n) i j (ξ n j)) (b i j)) ∧
      (∀ᶠ n in atTop, energy (p n) (z n - gramVector (P n) (h n) (ξ n)) ≤ η ^ 2) ∧
      dist (∑ i, ∑ j, ⟪a i, x (b i j)⟫) q ≤ η

/-- The physical pairing converges for every recovered weak test. -/
theorem GramRecovery.tendsto (h : GramRecovery S p z X x q)
    (hp : ∀ n ω, 0 ≤ p n ω) (hz : ∀ n, energy (p n) (z n) ≤ 1)
    (hx : WeakPairing S X x) :
    Tendsto (fun n => weightedPair (p n) (X n) (z n) (z n)) atTop (𝓝 q) := by
  obtain ⟨M, hM⟩ := hx.bounded
  apply tendsto_of_gram hp hM hz
  intro η hη
  obtain ⟨m, P, f, ξ, a, b, hs, hi, hc, ha, hb, he, hq⟩ := h η hη
  exact ⟨m, ⟨P, hs, hi, hc, f, ξ, fun i j => ⟪a i, x (b i j)⟫,
    fun i j => hx.pair _ _ _ _ (ha i) (hb i j)⟩, he, hq⟩

end UniqueCFT.Entropy.Kosaki
end
