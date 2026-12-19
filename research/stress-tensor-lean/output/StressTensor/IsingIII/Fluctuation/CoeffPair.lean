module

public import StressTensor.IsingIII.Fluctuation.Move

/-! Mixed spin differences only retain the selected unordered pair. Ordering
sites by coordinate sum makes all relevant pairs strictly ascending, so no
reverse orientation can contribute to the coefficient. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open QFTModel.Ising3D

namespace Coeff

variable {x y u v : Site} (σ : SpinConfiguration)

theorem mixed_sum {ι : Type} (s : Finset ι) (f : ι → SpinConfiguration → ℝ) :
    mixed (fun τ => ∑ i ∈ s, f i τ) x y σ = ∑ i ∈ s, mixed (f i) x y σ := by
  simp only [mixed, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem mixed_add (f g : SpinConfiguration → ℝ) :
    mixed (fun τ => f τ + g τ) x y σ = mixed f x y σ + mixed g x y σ := by
  unfold mixed
  ring

theorem mixed_sub (f g : SpinConfiguration → ℝ) :
    mixed (fun τ => f τ - g τ) x y σ = mixed f x y σ - mixed g x y σ := by
  unfold mixed
  ring

theorem mixed_div (f : SpinConfiguration → ℝ) (c : ℝ) :
    mixed (fun τ => f τ / c) x y σ = mixed f x y σ / c := by
  simp only [mixed, sub_div, add_div]

theorem mixed_weight (f : SpinConfiguration → ℝ) (c d : ℝ) :
    mixed (fun τ => -f τ / c * d) x y σ = -mixed f x y σ / c * d := by
  unfold mixed
  ring

/-- The degree increases by exactly one along a positive axial bond. -/
def degree (x : Site) : ℤ := ∑ k, x k

theorem degree_add (x : Site) (i : Fin 3) :
    degree (x + Pi.single i 1) = degree x + 1 := by
  simp [degree, Pi.single_apply, Finset.sum_add_distrib]

theorem degree_sub (x : Site) (i : Fin 3) :
    degree (x - Pi.single i 1) = degree x - 1 := by
  simp [degree, Pi.single_apply, Finset.sum_sub_distrib]

theorem ascending (hxy : degree x < degree y) (huv : degree u ≤ degree v) :
    mixed (fun τ => spinValue τ u * spinValue τ v) x y σ =
      if u = x ∧ v = y then 4 * spinValue σ x * spinValue σ y else 0 := by
  have hne : x ≠ y := fun h => (ne_of_lt hxy) (congrArg degree h)
  have hr : u = y → v ≠ x := by
    rintro rfl rfl
    exact hxy.not_ge huv
  simp only [mixed, spinValue_toggle, Finset.mem_singleton, Finset.mem_insert]
  by_cases hux : u = x
  · subst u
    by_cases hvy : v = y
    · subst v
      simp [hne, Ne.symm hne]
      ring
    by_cases hvx : v = x <;> simp [hne, hvx, hvy]
  by_cases huy : u = y
  · have hvx := hr huy
    by_cases hvy : v = y <;> simp [huy, Ne.symm hne, hvx, hvy]
  by_cases hvx : v = x
  · subst v
    simp [hne, hux, huy]
  by_cases hvy : v = y <;> simp [hux, huy, hvx, hvy, Ne.symm hne]

theorem absent (hxy : degree x < degree y) (huv : degree u ≤ degree v)
    (hne : degree v - degree u ≠ degree y - degree x) :
    mixed (fun τ => spinValue τ u * spinValue τ v) x y σ = 0 := by
  rw [ascending σ hxy huv, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact hne rfl

end Coeff

end StressTensor.IsingIII.Fluctuation
end
