module

public import StressTensor.Affine.Replica.Linear
public import StressTensor.Affine.Translation.Block
import UniqueCFT.Lattice.Sharp.Discarded

/-! Projected overlaps on two replicas. The block average is self-adjoint
and idempotent, so each increment is linear in one predictor difference
with the full projection carried by the opposite replica. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open QFTModel.Ising3D UniqueCFT.Sharp
open UniqueCFT.Observation.Signal Translation
open scoped RealInnerProductSpace

variable {Ω : Type*} {D : Finset Site} {κ : Type} [DecidableEq κ]
    (π : ↥D → κ) (b : Site → ℝ) (H K : ↥D → Ω → ℝ)

def vector (ω : Ω) : Space D := WithLp.toLp 2 (fun i : ↥D => b i.val * H i ω)

def high (ω : Ω) := vector b H ω - block π (vector b H ω)

def overlap (z : Ω × Ω) : ℝ := ⟪high π b H z.1, high π b H z.2⟫

def weight (ω : Ω) (i : ↥D) : ℝ := b i.val * high π b H ω i

theorem high_inner (ω τ : Ω) :
    ⟪high π b H ω, high π b K τ⟫ = ∑ i, weight π b K τ i * H i ω := by
  rw [high, inner_sub_left, show ⟪block π (vector b H ω), high π b K τ⟫ = 0 from
    block_orthogonal π _ _, sub_zero, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply]
  change b i.val * H i ω * high π b K τ i = b i.val * high π b K τ i * H i ω
  ring

theorem overlap_delta (z : Ω × Ω) :
    overlap π b H z - overlap π b K z =
      (∑ i, weight π b H z.2 i * (H i z.1 - K i z.1)) +
      ∑ i, weight π b K z.1 i * (H i z.2 - K i z.2) := by
  have cross := real_inner_comm (high π b K z.1) (high π b H z.2)
  rw [high_inner, high_inner] at cross
  unfold overlap
  rw [high_inner, real_inner_comm (high π b K z.2) (high π b K z.1), high_inner]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [cross]

theorem mean_abs {f : ↥D → ℝ} {B : ℝ} (i : ↥D)
    (h : ∀ j, π j = π i → |f j| ≤ B) : |cellMean π f i| ≤ B := by
  rw [abs_le]
  constructor
  · rw [← cellMean_const π (-B) i]
    exact cellMean_mono π i (fun j e => (abs_le.mp (h j e)).1)
  · rw [← cellMean_const π B i]
    exact cellMean_mono π i (fun j e => (abs_le.mp (h j e)).2)

theorem high_oscillation (ω : Ω) (i : ↥D) {B : ℝ}
    (h : ∀ j, π j = π i → |b i.val * H i ω - b j.val * H j ω| ≤ B) :
    |high π b H ω i| ≤ B := by
  have ha := mean_abs π (f := fun j => b i.val * H i ω - b j.val * H j ω) i h
  rw [cellMean_sub, cellMean_const] at ha
  exact ha

variable {b H K} {r d : ℝ}

theorem high_bound (hb : ∀ i ∈ D, (b i) ^ 2 ≤ d)
    (hH : ∀ i ω, |H i ω| ≤ r) (ω : Ω) (i : ↥D) :
    |high π b H ω i| ≤ 2 * Real.sqrt d * r := by
  have h (j : ↥D) : |b j.val * H j ω| ≤ Real.sqrt d * r := by
    rw [abs_mul]
    exact mul_le_mul (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hb _ j.property))
      (hH j ω) (abs_nonneg _) (Real.sqrt_nonneg _)
  refine high_oscillation π b H ω i fun j _ => ?_
  exact (abs_sub _ _).trans ((add_le_add (h i) (h j)).trans_eq (by ring))

theorem weight_bound (hd : 0 ≤ d) (hb : ∀ i ∈ D, (b i) ^ 2 ≤ d)
    (hH : ∀ i ω, |H i ω| ≤ r) (ω : Ω) (i : ↥D) :
    |weight π b H ω i| ≤ 2 * d * r := by
  rw [weight, abs_mul]
  have hj : |b i.val| ≤ Real.sqrt d :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hb _ i.property)
  refine (mul_le_mul hj (high_bound π hb hH ω i) (abs_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← mul_assoc, mul_left_comm (Real.sqrt d) 2, Real.mul_self_sqrt hd]

variable [Fintype Ω] {p : Ω → ℝ} {σ : ↥D → Ω → ℝ}
    {C B A : Type*} [Fintype C] [Fintype B] {V L x M γ : ℝ}

theorem overlap_step (step : PredictorStep p σ H K C B A V L x r)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) (hb : ∀ i ∈ D, (b i) ^ 2 ≤ d)
    (hV : (D.card : ℝ) ≤ V) (hL : 0 ≤ L) (hx : 0 < x) (hd : 0 ≤ d)
    (hM : 0 ≤ M) (hsize : V * d * r ^ 2 ≤ M * x ^ (-(2 * γ))) :
    Subgaussian (pairWeight p) (fun z => overlap π b H z - overlap π b K z)
      ((Fintype.card C : ℝ) * (8 * L * M * x ^ (3 / 2 - 2 * γ))) := by
  let cost := (Fintype.card C : ℝ) * (4 * L * M * x ^ (3 / 2 - 2 * γ))
  have ha : 0 ≤ cost := by unfold cost; positivity
  have hV' : (Fintype.card ↥D : ℝ) ≤ V := by simpa using hV
  have hbefore : Subgaussian (pairWeight p)
      (fun z => ∑ i, weight π b H z.2 i * (H i z.1 - K i z.1)) cost :=
    lift_left hp h1 ha fun τ => linear_step step hp h1 _
      (weight_bound π hd hb step.bound_before τ) hV' hL hx hd hM hsize
  have hafter : Subgaussian (pairWeight p)
      (fun z => ∑ i, weight π b K z.1 i * (H i z.2 - K i z.2)) cost :=
    lift_right hp h1 ha fun ω => linear_step step hp h1 _
      (weight_bound π hd hb step.bound_after ω) hV' hL hx hd hM hsize
  have hc : cost + cost = (Fintype.card C : ℝ) * (8 * L * M * x ^ (3 / 2 - 2 * γ)) :=
    by unfold cost; ring
  simp_rw [overlap_delta, ← hc]
  exact hbefore.add hafter (pairWeight_nonneg hp) (pairWeight_sum h1)

end StressTensor.Affine.Replica
end
