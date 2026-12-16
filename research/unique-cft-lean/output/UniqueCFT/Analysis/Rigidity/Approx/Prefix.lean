module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss

/-! Projection to a finite group of coefficients and translation
in the exponent lattice. Both operations keep the same weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Finset
open scoped Classical

variable {σ : Type} {f g : MvPowerSeries σ ℂ}
    {w : (σ →₀ ℕ) →+ ℕ} {r C : ℝ}

def cutPrefix (f : MvPowerSeries σ ℂ) (s : Finset (σ →₀ ℕ)) : MvPowerSeries σ ℂ :=
  fun i => if i ∈ s then coeff i f else 0

theorem prefix_coeff (f : MvPowerSeries σ ℂ) (s : Finset (σ →₀ ℕ)) (i : σ →₀ ℕ) :
    coeff i (cutPrefix f s) = if i ∈ s then coeff i f else 0 := rfl

theorem prefix_bound (hr : 0 ≤ r) (f : MvPowerSeries σ ℂ) (s : Finset (σ →₀ ℕ)) :
    Bound (cutPrefix f s) w r (∑ i ∈ s, ‖coeff i f‖*r^w i) := by
  intro t
  calc
    _ = ∑ i ∈ t ∩ s, ‖coeff i f‖*r^w i := by
      rw [← filter_mem_eq_inter,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [prefix_coeff]
      split <;> simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun _ _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

theorem prefix_mul {m n : ℕ} {i : σ →₀ ℕ} {s : Finset (σ →₀ ℕ)}
    (hf : ∀ j, w j ≤ m → j ∈ s) (hg : ∀ j, w j < n → coeff j g = 0)
    (hi : w i ≤ m+n) : coeff i (cutPrefix f s*g) = coeff i (f*g) := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro z hz
  rw [prefix_coeff]
  rcases lt_or_ge (w z.2) n with he|he
  · rw [hg _ he,mul_zero,mul_zero]
  have hm := congrArg w (mem_antidiagonal.mp hz)
  rw [map_add] at hm
  rw [ite_eq_left (hf _ (by omega))]

theorem Bound.translate (h : Bound f w r C) (j : σ →₀ ℕ) (s : Finset (σ →₀ ℕ)) :
    (∑ i ∈ s, ‖coeff (i+j) f‖ * r ^ w (i+j)) ≤ C := by
  have hi : Set.InjOn (fun i : σ →₀ ℕ => i+j) s := fun _ _ _ _ he => add_right_cancel he
  simpa only [sum_image hi] using h (s.image fun i => i+j)

end UniqueCFT.Rigidity.Approx
end
