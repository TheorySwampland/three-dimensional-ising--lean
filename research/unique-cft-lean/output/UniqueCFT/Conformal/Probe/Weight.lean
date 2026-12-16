module

public import UniqueCFT.Conformal.Probe.Kernel
public import UniqueCFT.Conformal.Probe.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Magnetic weights, including arbitrary fixed masks, are applied
after the unweighted spatial estimate. No derivative of a mask enters
this argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Observation.Collision Overlap Filter

variable {I X Ω B : Type*} [Fintype Ω] {n : ℕ} {W H : ℝ}

private theorem prod_bound {u : I → ℝ} (hu : ∀ i, |u i| ≤ W) (s : Finset I) :
    |∏ i ∈ s, u i| ≤ W ^ s.card := by
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hu i)

/-- The difference of two products has a purely exponential price. -/
theorem prod_diff_le {u v : I → ℝ} (hw : 1 ≤ W) (hh : 0 ≤ H)
    (hu : ∀ i, |u i| ≤ W) (hv : ∀ i, |v i| ≤ W) (hd : ∀ i, |u i - v i| ≤ H)
    (s : Finset I) :
    |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| ≤ H * (2 * W) ^ s.card := by
  classical
  have hw₀ := zero_le_one.trans hw
  induction s using Finset.induction_on with
  | empty => simpa using hh
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, Finset.card_insert_of_notMem his, pow_succ]
    let U := ∏ j ∈ s, u j
    let V := ∏ j ∈ s, v j
    have hV : |V| ≤ (2 * W) ^ s.card :=
      (prod_bound hv s).trans (pow_le_pow_left₀ hw₀ (by linarith) _)
    calc
      |u i * U - v i * V| = |u i * (U - V) + (u i - v i) * V| := by ring_nf
      _ ≤ |u i| * |U - V| + |u i - v i| * |V| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      _ ≤ W * (H * (2 * W) ^ s.card) + H * (2 * W) ^ s.card :=
        add_le_add (mul_le_mul (hu i) ih (abs_nonneg _) hw₀)
          (mul_le_mul (hd i) hV (abs_nonneg _) hh)
      _ ≤ _ := by
        have hh' : 0 ≤ H * (2 * W) ^ s.card := by positivity
        linarith [mul_nonneg (sub_nonneg.mpr hw) hh']

/-- A spatial signal at time t after applying the magnetic weight. -/
def profile (ξ : Ω → X → ℝ) (g : X → ℝ → X) (w : X → ℝ)
    (t : ℝ) (σ : Ω) (x : X) : ℝ := w x * ξ σ (g x t)

theorem weighted_profile (p : Ω → ℝ) (ξ : Ω → X → ℝ) (g : X → ℝ → X) (w : X → ℝ)
    (t : ℝ) (x : Fin n → X) :
    weightedMoment p 1 (profile ξ g w t) x =
      (∏ i, w (x i)) * weightedMoment p 1 ξ (positions g x t) := by
  simp only [weightedMoment, profile, positions, Finset.prod_mul_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : B → Ω → ℝ} {ξ : Ω → X → ℝ} {g : X → ℝ → X} {u v : X → ℝ}

/-- The correction from changing weights needs just the original kernel
at t = 0. Both profiles use the very same exterior spin prior. -/
theorem weighted_difference (z : B × (Fin n → X)) :
    difference p p (profile ξ g u 0) (profile ξ g v 1) n z =
      ((∏ i, u (z.2 i)) - ∏ i, v (z.2 i)) * kernel p ξ n z.1 (positions g z.2 0) -
      (∏ i, v (z.2 i)) * displacement (kernel p ξ n) (positions g) z := by
  simp only [difference, weighted_profile, displacement, kernel]
  ring

private theorem sq_prod_sub {a b x y U V : ℝ} (ha : |a| ≤ U) (hb : |b| ≤ V) :
    (a * x - b * y) ^ 2 ≤ 2 * U ^ 2 * x ^ 2 + 2 * V ^ 2 * y ^ 2 := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hu hv
  nlinarith [sq_nonneg (a * x + b * y), mul_le_mul_of_nonneg_right hu (sq_nonneg x),
    mul_le_mul_of_nonneg_right hv (sq_nonneg y)]

variable [MeasurableSpace X] [MeasurableSpace B] {κ : Measure (B × (Fin n → X))}

theorem integral_weighted_difference (hw : 1 ≤ W) (hh : 0 ≤ H)
    (hu : ∀ᵐ z ∂κ, ∀ i, |u (z.2 i)| ≤ W)
    (hv : ∀ᵐ z ∂κ, ∀ i, |v (z.2 i)| ≤ W)
    (hd : ∀ᵐ z ∂κ, ∀ i, |u (z.2 i) - v (z.2 i)| ≤ H)
    (hi : MemLp (fun z => kernel p ξ n z.1 (positions g z.2 0)) 2 κ)
    (hj : MemLp (displacement (kernel p ξ n) (positions g)) 2 κ) :
    (∫ z, difference p p (profile ξ g u 0) (profile ξ g v 1) n z ^ 2 ∂κ) ≤
      2 * (H * (2 * W) ^ n) ^ 2 * (∫ z, kernel p ξ n z.1 (positions g z.2 0) ^ 2 ∂κ) +
      2 * (W ^ n) ^ 2 * ∫ z, displacement (kernel p ξ n) (positions g) z ^ 2 ∂κ := by
  have hi' := hi.integrable_sq.const_mul (2 * (H * (2 * W) ^ n) ^ 2)
  have hj' := hj.integrable_sq.const_mul (2 * (W ^ n) ^ 2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi'.add hj') ?_).trans_eq ?_
  · filter_upwards [hu, hv, hd] with z huz hvz hdz
    rw [weighted_difference]
    have h₁ := prod_diff_le (u := fun i => u (z.2 i)) (v := fun i => v (z.2 i))
      hw hh huz hvz hdz Finset.univ
    have h₂ := prod_bound (u := fun i => v (z.2 i)) hvz Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    exact sq_prod_sub h₁ h₂
  · simp only [Pi.add_apply]
    rw [integral_add hi' hj', integral_const_mul, integral_const_mul]

end UniqueCFT.Probe
end
