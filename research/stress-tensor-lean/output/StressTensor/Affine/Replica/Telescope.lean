module

public import StressTensor.Affine.Replica.Overlap

/-! Stop the predictor telescope at a scale above the cell width and
below the macroscopic report scale. The initial part is subgaussian, with
a strictly positive power of the stopping width. Only the terminal pair
requires a spatial modulus. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open QFTModel.Ising3D UniqueCFT.Observation.Signal

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {D : Finset Site}
    {κ : Type} [DecidableEq κ] (π : ↥D → κ) {b : Site → ℝ}
    {C : Type*} [Fintype C] {B A : ℕ → Type*} [∀ k, Fintype (B k)]
    {V L d M γ : ℝ} {m n : ℕ}

/-- Constant in the deviation parameter, without the terminal width. -/
def cost (c : ℕ) (L M γ : ℝ) : ℝ :=
  c * (8 * L * M) / (1 - (1 / 2 : ℝ) ^ (3 / 2 - 2 * γ))

private theorem prefix_width {k : ℕ} (hk : k ≤ n) (hn : n ≤ m) (β : ℝ) :
    dyadicWidth (m+1) k ^ β =
      dyadicWidth (m+1) n ^ β * ((1/2 : ℝ) ^ β) ^ (n + 1 - 1 - k) := by
  rw [dyadicWidth_rpow, dyadicWidth_rpow, ← pow_add]
  congr 1
  omega

theorem overlap_telescope {σ : ↥D → Ω → ℝ} (P : ℕ → ↥D → Ω → ℝ)
    (hn : n ≤ m) (r : ℕ → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) (hzero : P 0 = σ)
    (steps : ∀ k ≤ n, PredictorStep p σ (P k) (P (k+1)) C (B k) (A k)
      V L (dyadicWidth (m+1) k) (r k))
    (hb : ∀ i ∈ D, (b i) ^ 2 ≤ d)
    (hV : (D.card : ℝ) ≤ V) (hL : 0 ≤ L) (hd : 0 ≤ d) (hM : 0 ≤ M) (hγ : γ < 3/4)
    (hsize : ∀ k ≤ n, V * d * r k ^ 2 ≤ M * dyadicWidth (m+1) k ^ (-(2 * γ))) :
    Subgaussian (pairWeight p)
      (fun z => overlap π b σ z - overlap π b (P (n+1)) z)
      (cost (Fintype.card C) L M γ * dyadicWidth (m+1) n ^ (3/2 - 2*γ)) := by
  let β := 3 / 2 - 2 * γ
  have hβ : 0 < β := by unfold β; linarith only [hγ]
  let c := (Fintype.card C : ℝ) * (8 * L * M)
  let a (k : ℕ) := (Fintype.card C : ℝ) *
    (8 * L * M * dyadicWidth (m+1) k ^ β)
  have hg := subgaussian_telescope (pairWeight p) (fun k => overlap π b (P k))
    (n+1) a (pairWeight_nonneg hp) (pairWeight_sum h1)
    (fun k hk => overlap_step π (steps k (Nat.le_of_lt_succ hk)) hp h1 hb hV hL
      (dyadicWidth_pos _ _) hd hM (hsize k (Nat.le_of_lt_succ hk)))
  rw [hzero] at hg
  apply hg.mono
  have hscale := dyadicWidth_pos (m+1) n
  have hbounded := geometric_cost_le (n+1) a
    (A := c * dyadicWidth (m+1) n ^ β) (θ := (1/2 : ℝ) ^ β)
    (by unfold c; positivity) (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
    (fun k hk => by
      unfold a c
      rw [prefix_width (Nat.le_of_lt_succ hk) hn]
      exact le_of_eq (by ring))
  exact hbounded.trans_eq (by unfold cost c β; ring)

/-- The absolute-value Laplace bound uses the same deviation parameter
for both signs. No centering assumption is needed for the last term. -/
theorem laplace_abs {X Y : Ω → ℝ} {a B t : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hX : Subgaussian p (fun ω => X ω - Y ω) a)
    (hY : ∀ ω, |Y ω| ≤ B) (ht : 0 ≤ t) :
    (∑ ω, p ω * Real.exp (t * |X ω|)) ≤
      2 * Real.exp (a ^ 2 * t ^ 2 / 2 + t * B) := by
  have h (ω : Ω) :
      Real.exp (t * |X ω|) ≤
        (Real.exp (t * (X ω - Y ω)) + Real.exp (-t * (X ω - Y ω))) * Real.exp (t * B) := by
    rw [add_mul, ← Real.exp_add, ← Real.exp_add]
    rcases le_total 0 (X ω) with hx | hx
    · rw [abs_of_nonneg hx]
      refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hY ω)).2 ht]
    rw [abs_of_nonpos hx]
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hY ω)).1 ht]
  refine (Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hp ω))).trans ?_
  simp only [← mul_assoc, ← Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [Real.exp_add, ← mul_assoc, two_mul]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (hX.bound t) (by simpa only [neg_sq] using hX.bound (-t)))
    (Real.exp_pos _).le

end StressTensor.Affine.Replica
end
