module

public import UniqueCFT.Entropy.Kosaki.WeakPairing
public import UniqueCFT.Entropy.Kosaki.Weak
import Mathlib.Tactic.Linarith

/-! Joint-state and product-state lower semicontinuity on the two-sided
Hilbert space. The joint comparison words can act on a larger region.
Only the original tests need be represented by the small matrices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap Mutual
open scoped Topology RealInnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}

theorem weightedPair_minorant (hp : ∀ ω, 0 ≤ p ω) (z : Ω → H) (X Y : H →L[ℝ] H) :
    2 * weightedPair p ((adjoint Y).comp X) z z -
      weightedPair p ((adjoint Y).comp Y) z z ≤
      weightedPair p ((adjoint X).comp X) z z := by
  simp only [weightedPair, Finset.mul_sum, ← Finset.sum_sub_distrib,
    comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]
  apply Finset.sum_le_sum
  intro ω _
  have h := mul_nonneg (hp ω) (sq_nonneg ‖Y (z ω) - X (z ω)‖)
  rw [norm_sub_sq_real] at h
  linarith only [h]

private theorem joint_difference (r : (H →L[ℝ] H) →ₗ[ℝ] ℝ)
    (hs : ∀ T, r (adjoint T) = r T) (x y : H →L[ℝ] H) :
    r ((adjoint (x - y)).comp (x - y)) =
      r ((adjoint x).comp x) - (2 * r ((adjoint y).comp x) - r ((adjoint y).comp y)) := by
  have hh := hs ((adjoint x).comp y)
  rw [adjoint_comp, adjoint_adjoint] at hh
  simp only [map_sub, sub_comp, comp_sub]
  linarith only [hh]

end

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : (∀ n, H n) → E → Prop}
    {X : ∀ n, H n →L[ℝ] H n} {x : E →L[ℝ] E} {ω : ∀ n, H n} {Ω : E}

/-- The product-state square is a vacuum norm. A single strong recovery
sequence for the limiting adjoint vector gives the lower bound. -/
theorem WeakPairing.product_lower (hx : WeakPairing S X x)
    (hp : ∀ u v a b, S u a → S v b → Tendsto (fun n => ⟪u n, v n⟫) atTop (𝓝 ⟪a, b⟫))
    (hω : S ω Ω) (hu : ∃ u, S u (adjoint x Ω)) :
    SquareLower (fun n => ‖adjoint (X n) (ω n)‖ ^ 2) (‖adjoint x Ω‖ ^ 2) := by
  obtain ⟨u, hu⟩ := hu
  intro η hη
  have h₁ := hx.adjoint_weak.pair _ _ _ _ hu hω
  have h₂ := hp _ _ _ _ hu hu
  refine ⟨_, _, _, _, h₁, h₂, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq]
    linarith
  · intro n
    have h := sq_nonneg ‖u n - adjoint (X n) (ω n)‖
    rw [norm_sub_sq_real] at h
    rw [real_inner_self_eq_norm_sq]
    linarith only [h]

variable {B R : ℕ → Type*} [∀ n, Fintype (B n)] [∀ n, Fintype (R n)]
    {p : ∀ n, B n × R n → ℝ} {z : ∀ n, B n × R n → H n}
    {r : (E →L[ℝ] E) →ₗ[ℝ] ℝ}

/-- Approximation in the limiting joint-state seminorm and Gram recovery
for the mixed products. No strong approximation of X itself is required. -/
def JointRecovery (S : (∀ n, H n) → E → Prop)
    (p : ∀ n, B n × R n → ℝ) (z : ∀ n, B n × R n → H n)
    (X : ∀ n, H n →L[ℝ] H n) (x : E →L[ℝ] E)
    (r : (E →L[ℝ] E) →ₗ[ℝ] ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (Y : ∀ n, H n →L[ℝ] H n) (y : E →L[ℝ] E),
    StrongAction S Y y ∧ r ((adjoint (x - y)).comp (x - y)) ≤ η ∧
    GramRecovery S p z (fun n => (adjoint (Y n)).comp (X n)) ((adjoint y).comp x)
      (r ((adjoint y).comp x)) ∧
    GramRecovery S p z (fun n => (adjoint (Y n)).comp (Y n)) ((adjoint y).comp y)
      (r ((adjoint y).comp y))

theorem JointRecovery.lower (h : JointRecovery S p z X x r)
    (hp : ∀ n i, 0 ≤ p n i) (hz : ∀ n, energy (p n) (z n) ≤ 1)
    (hs : ∀ u v a b, S u a → S v b → Tendsto (fun n => ⟪u n, v n⟫) atTop (𝓝 ⟪a, b⟫))
    (hr : ∀ T, r (adjoint T) = r T) (hx : WeakPairing S X x) :
    SquareLower (fun n => weightedPair (p n) ((adjoint (X n)).comp (X n)) (z n) (z n))
      (r ((adjoint x).comp x)) := by
  intro η hη
  obtain ⟨Y, y, hy, he, h₁, h₂⟩ := h η hη
  rw [joint_difference r hr] at he
  refine ⟨_, _, _, _, h₁.tendsto hp hz (hx.adjoint_left hy),
    h₂.tendsto hp hz ((hy.weak hs).adjoint_left hy), ?_,
    fun n => weightedPair_minorant (hp n) (z n) (X n) (Y n)⟩
  linarith only [he]

variable {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {ρ V : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {k : ℕ → ℕ}

/-- The three scalar identifications are needed only on the physical
test, its joint square and its product-state square. -/
theorem WeakTestLimit.of_gram (hx : WeakPairing S X x)
    (hp : ∀ n i, 0 ≤ p n i) (hz : ∀ n, energy (p n) (z n) ≤ 1)
    (hs : ∀ u v a b, S u a → S v b → Tendsto (fun n => ⟪u n, v n⟫) atTop (𝓝 ⟪a, b⟫))
    (hr : ∀ T, r (adjoint T) = r T)
    (hg : GramRecovery S p z X x (r x)) (hj : JointRecovery S p z X x r)
    (hω : S ω Ω) (hu : ∃ u, S u (adjoint x Ω))
    (hlin : ∀ n, (ρ (k n) * V (k n)).trace = weightedPair (p n) (X n) (z n) (z n))
    (hdom : ∀ n, domainPair (ρ (k n)) (V (k n)) (V (k n)) =
      weightedPair (p n) ((adjoint (X n)).comp (X n)) (z n) (z n))
    (hran : ∀ n, rangePair (product (ρ (k n))) (V (k n)) (V (k n)) =
      ‖adjoint (X n) (ω n)‖ ^ 2) :
    WeakTestLimit ρ V k (r x) (r ((adjoint x).comp x)) (‖adjoint x Ω‖ ^ 2) := by
  constructor
  · exact (hg.tendsto hp hz hx).congr fun n => (hlin n).symm
  · simp only [hdom]
    exact hj.lower hp hz hs hr hx
  · simp only [hran]
    exact hx.product_lower hs hω hu

end UniqueCFT.Entropy.Kosaki
end
