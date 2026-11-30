module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Removing the two middle spectral cutoffs in the angular estimate.
The logarithm is essential because harmonic measure decreases exponentially with strip height. -/

@[expose] public section
namespace NonzeroQFT

open Filter
open scoped Topology

/-- Finite version of (A49) of the rotation audit. Below scale 1+s one sums a
geometric progression; above it the double exponential is summable uniformly in s. -/
theorem dyadic_cutoff_sum_le (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    ∑ j ∈ Finset.range N, (4 : ℝ)^j * Real.exp (-Real.exp (4^j - s)) ≤
      20 * (1 + s) := by
  let t (j : ℕ) : ℝ := 4^j
  let low (j : ℕ) := if t j ≤ 2*(1+s) then t j else 0
  have hl : ∀ n, ∑ j ∈ Finset.range n, low j ≤ 4*(1+s) := by
    intro n
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      by_cases hn : t n ≤ 2*(1+s)
      · calc
          _ ≤ ∑ j ∈ Finset.range (n+1), (4:ℝ)^j := by
            apply Finset.sum_le_sum
            intro j _
            dsimp [low, t]; split
            · exact le_rfl
            · positivity
          _ ≤ 2 * t n := by
            rw [geom_sum_eq (by norm_num : (4:ℝ) ≠ 1), pow_succ]
            dsimp [t]
            linarith [show 0 ≤ (4:ℝ)^n by positivity]
          _ ≤ _ := by linarith
      · simpa [Finset.sum_range_succ, low, hn] using ih
  have ht (j : ℕ) : t j * Real.exp (-Real.exp (t j - s)) ≤ low j + 8*(1/2:ℝ)^j := by
    have hp : 0 < t j := by dsimp [t]; positivity
    by_cases h : t j ≤ 2*(1+s)
    · simp only [low, ite_eq_left h]
      exact (mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_nonneg _)))).trans
        (le_add_of_nonneg_right (by positivity))
    · simp only [low, ite_eq_right h, zero_add]
      have hu : t j / 2 ≤ Real.exp (t j - s) := by linarith [Real.add_one_le_exp (t j - s)]
      have he := Real.pow_div_factorial_le_exp _ (Real.exp_nonneg (t j - s)) 2
      norm_num at he
      have he' : (t j)^2 ≤ 8 * Real.exp (Real.exp (t j - s)) := by
        nlinarith [sq_le_sq' (by linarith [Real.exp_nonneg (t j - s)] : -Real.exp (t j - s) ≤ t j / 2) hu]
      calc
        _ ≤ 8 / t j := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hp]
          nlinarith
        _ ≤ _ := by
          simp only [t, div_eq_mul_inv, ← inv_pow]
          gcongr
          norm_num
  calc
    _ ≤ ∑ j ∈ Finset.range N, (low j + 8*(1/2:ℝ)^j) := Finset.sum_le_sum fun j _ => ht j
    _ = (∑ j ∈ Finset.range N, low j) + 8 * ∑ j ∈ Finset.range N, (1/2:ℝ)^j := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith [hl N, sum_geometric_two_le N]

/-- The spectral-cutoff telescope at a fixed complex angle has logarithmic loss
in the inverse harmonic measure. The parameter s is its negative logarithm. -/
theorem norm_limit_of_dyadic_cutoff {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {x : E} {s B : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hlim : Tendsto u atTop (𝓝 x)) (hzero : ‖u 0‖ ≤ B)
    (hstep : ∀ j, ‖u (j+1) - u j‖ ≤ B * (4^j * Real.exp (-Real.exp (4^j - s)))) :
    ‖x‖ ≤ B * (1 + 20 * (1+s)) := by
  apply le_of_tendsto' hlim.norm
  intro n
  have hsum : ‖u n - u 0‖ ≤ B * (20 * (1+s)) := by
    rw [← Finset.sum_range_sub (f := u)]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖u (j+1) - u j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range n, B * (4^j * Real.exp (-Real.exp (4^j - s))) :=
        Finset.sum_le_sum fun j _ => hstep j
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (dyadic_cutoff_sum_le s hs n) hB
  calc
    _ ≤ ‖u n - u 0‖ + ‖u 0‖ := norm_le_norm_sub_add ..
    _ ≤ _ := by linarith

/-- The cutoff error estimate (A48) gives the angular envelope (A50) if the
initial cutoff costs at most exp(3|Im z|) and the negative logarithm of the
harmonic measure grows at most linearly with strip height. -/
theorem angular_bound_of_cutoff_telescope (F : ℂ → ℂ) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hcut : ∀ z, ∃ (s : ℝ) (u : ℕ → ℂ), 0 ≤ s ∧ s ≤ L * (1 + |z.im|) ∧
      Tendsto u atTop (𝓝 (F z)) ∧ ‖u 0‖ ≤ A * Real.exp (3 * |z.im|) ∧
      ∀ j, ‖u (j+1) - u j‖ ≤ (A * Real.exp (3 * |z.im|)) *
        (4^j * Real.exp (-Real.exp (4^j - s)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|) := by
  refine ⟨A * (21 + 20 * L), by positivity, fun z => ?_⟩
  obtain ⟨s, u, hs, hsL, huv, hzero, hstep⟩ := hcut z
  calc
    _ ≤ (A * Real.exp (3 * |z.im|)) * (1 + 20 * (1+s)) :=
      norm_limit_of_dyadic_cutoff hs (by positivity) huv hzero hstep
    _ ≤ (A * Real.exp (3 * |z.im|)) * ((21 + 20 * L) * (1 + |z.im|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [abs_nonneg z.im]
    _ = _ := by ring

end NonzeroQFT
