module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Eliminate an auxiliary record before taking the limit of a bounded
operator test. The boundary projections implement the observed record.
Only the real Hilbert structure is used, so this also applies after
restriction of scalars to the real part of a complex Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B R ι : Type*} [Fintype B] [Fintype R] [Fintype ι]

/-- The conditional second moment of two auxiliary functions acts by
multiplication on each observed boundary sector. -/
def gramAction (p : B × R → ℝ) (P : B → H →ₗ[ℝ] H) (h : ι → R → ℝ)
    (i j : ι) (x : H) : H :=
  ∑ b, (∑ r, p (b, r) * h i r * h j r) • P b x

/-- A finite separated sum on a boundary sector and an auxiliary record. -/
def gramVector (P : B → H →ₗ[ℝ] H) (h : ι → R → ℝ) (ξ : ι → H) (ω : B × R) : H :=
  P ω.1 (∑ i, h i ω.2 • ξ i)

variable {Ω : Type*} [Fintype Ω]

/-- An operator pairing averaged over the records. -/
def weightedPair (p : Ω → ℝ) (X : H →L[ℝ] H) (z y : Ω → H) : ℝ :=
  ∑ ω, p ω * ⟪z ω, X (y ω)⟫

/-- The square Hilbert norm averaged over the same records. -/
def energy (p : Ω → ℝ) (z : Ω → H) : ℝ :=
  ∑ ω, p ω * ‖z ω‖ ^ 2

/-- Conditional Gram expansion. The operator commutes with the boundary
record and need not commute with the other factors in the vectors. -/
theorem weightedPair_gram (p : B × R → ℝ) (P : B → H →ₗ[ℝ] H)
    (hs : ∀ b u v, ⟪P b u, v⟫ = ⟪u, P b v⟫) (hi : ∀ b u, P b (P b u) = P b u)
    (h : ι → R → ℝ) (ξ : ι → H) (X : H →L[ℝ] H)
    (hc : ∀ b u, P b (X u) = X (P b u)) :
    weightedPair p X (gramVector P h ξ) (gramVector P h ξ) =
      ∑ i, ∑ j, ⟪ξ i, X (gramAction p P h i j (ξ j))⟫ := by
  have hp (b : B) (u v : H) : ⟪P b u, X (P b v)⟫ = ⟪u, X (P b v)⟫ := by
    rw [hs, hc, hi]
  simp only [weightedPair, gramVector, map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type, gramAction, map_sum, map_smul, inner_sum,
    real_inner_smul_right, Finset.sum_mul, mul_assoc, mul_left_comm]

theorem abs_weightedPair_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : H →L[ℝ] H) (z y : Ω → H) :
    |weightedPair p X z y| ≤ ‖X‖ * (Real.sqrt (energy p z) * Real.sqrt (energy p y)) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun ω => Real.sqrt (p ω) * ‖z ω‖) (fun ω => Real.sqrt (p ω) * ‖y ω‖)
  simp only [mul_pow, Real.sq_sqrt (hp _)] at hcs
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hcs (norm_nonneg X)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [abs_mul, abs_of_nonneg (hp ω)]
  have hh := (abs_real_inner_le_norm (z ω) (X (y ω))).trans
    (mul_le_mul_of_nonneg_left (X.le_opNorm (y ω)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hh (hp ω)).trans_eq ?_
  rw [mul_mul_mul_comm (Real.sqrt (p ω)), Real.mul_self_sqrt (hp ω)]
  ring

/-- Replacing the vector by an approximation costs only its mean-square
error and the two individual energies, uniformly on the operator ball. -/
theorem weightedPair_error (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : H →L[ℝ] H) (z y : Ω → H) :
    |weightedPair p X z z - weightedPair p X y y| ≤
      ‖X‖ * Real.sqrt (energy p (z - y)) *
        (Real.sqrt (energy p z) + Real.sqrt (energy p y)) := by
  have he : weightedPair p X z z - weightedPair p X y y =
      weightedPair p X (z - y) z + weightedPair p X y (z - y) := by
    simp only [weightedPair, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Pi.sub_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_weightedPair_le p hp X (z - y) z)
    (abs_weightedPair_le p hp X y (z - y))).trans_eq ?_
  ring

end UniqueCFT.Entropy.Kosaki
end
