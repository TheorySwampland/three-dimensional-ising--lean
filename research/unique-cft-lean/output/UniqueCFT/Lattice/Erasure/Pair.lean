module

public import UniqueCFT.Lattice.Erasure.Pin

/-!
# Opposite terminal signs in two independent copies

A symmetric test on different terminal colors has twice its contribution
from the ordered color assignment (+,-). The expected product of two
half-differences is half the truncated correlation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation Mixture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The part of the spin in the disagreement sector. -/
def delta (x : V) (σ τ : V → Bool) : ℝ := (DSS.sgn (σ x) - DSS.sgn (τ x)) / 2

variable (J : V → V → ℝ) (h : V → ℝ) (x : V)

/-- Average of a test with opposite signs imposed at the terminal. -/
def opposite (F : (V → Bool) → (V → Bool) → ℝ) : ℝ :=
  pairMean (pinnedLaw J h x true) (pinnedLaw J h x false) F

/-- Average before imposing any condition on the terminal. -/
def independent (F : (V → Bool) → (V → Bool) → ℝ) : ℝ :=
  pairMean (Gibbs.prior J h) (Gibbs.prior J h) F

theorem independent_dissent (F : (V → Bool) → (V → Bool) → ℝ)
    (hs : ∀ σ τ, F σ τ = F τ σ) :
    independent J h (fun σ τ => if σ x ≠ τ x then F σ τ else 0) =
      2 * pinProb J h x true * pinProb J h x false * opposite J h x F := by
  let f (σ τ : V → Bool) := pinnedLaw J h x true σ * pinnedLaw J h x false τ * F σ τ
  have he (σ τ : V → Bool) :
      Gibbs.prior J h σ * Gibbs.prior J h τ * (if σ x ≠ τ x then F σ τ else 0) =
        pinProb J h x true * pinProb J h x false * (f σ τ + f τ σ) := by
    unfold f
    rw [mul_add, ← mul_assoc _ _ (F σ τ), ← mul_assoc _ _ (F τ σ),
      mul_mul_mul_comm (pinProb _ _ _ _) _ (pinnedLaw _ _ _ _ σ),
      mul_mul_mul_comm (pinProb _ _ _ _) _ (pinnedLaw _ _ _ _ τ)]
    simp only [pinProb_mul_pinnedLaw]
    rw [hs τ σ]
    cases σ x <;> cases τ x <;> simp [mul_comm]
  have hf : (∑ σ, ∑ τ, f τ σ) = ∑ σ, ∑ τ, f σ τ := Finset.sum_comm
  simp only [independent, pairMean, he, ← Finset.mul_sum, Finset.sum_add_distrib, hf]
  change _ = 2 * _ * _ * (∑ σ, ∑ τ, f σ τ)
  ring

theorem independent_prod (f k : (V → Bool) → ℝ) :
    independent J h (fun σ τ => f σ * k τ) = DSS.average J h f * DSS.average J h k := by
  have hm (H : (V → Bool) → ℝ) :
      DSS.average J h H = ∑ σ, Gibbs.prior J h σ * H σ := by
    simp only [DSS.average, Gibbs.prior, div_mul_eq_mul_div, ← Finset.sum_div]
    congr! 3
  rw [hm, hm, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => mul_mul_mul_comm _ _ _ _

theorem independent_delta (i : V) :
    independent J h (fun σ τ => delta x σ τ * delta i σ τ) =
      (DSS.correlation J h x i - DSS.mean J h x * DSS.mean J h i) / 2 := by
  let f (σ : V → Bool) := DSS.sgn (σ x)
  let k (σ : V → Bool) := DSS.sgn (σ i)
  let u (σ : V → Bool) := f σ * k σ
  let one : (V → Bool) → ℝ := fun _ => 1
  have he : independent J h (fun σ τ => delta x σ τ * delta i σ τ) =
      (independent J h (fun σ τ => u σ * one τ) + independent J h (fun σ τ => one σ * u τ) -
        independent J h (fun σ τ => f σ * k τ) - independent J h (fun σ τ => k σ * f τ)) / 4 := by
    simp only [independent, pairMean, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [u, f, k, one, delta]
    ring
  rw [he, independent_prod, independent_prod, independent_prod, independent_prod]
  unfold one
  rw [DSS.average_const]
  change (DSS.correlation J h x i * 1 + 1 * DSS.correlation J h x i -
    DSS.mean J h x * DSS.mean J h i - DSS.mean J h i * DSS.mean J h x) / 4 = _
  ring

end UniqueCFT.Erasure

end
