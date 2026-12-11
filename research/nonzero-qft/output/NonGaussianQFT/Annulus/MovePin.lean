module

public import NonGaussianQFT.Annulus.Basic

/-! A pin at `x` and its reflection is an axial correlation at twice the
height. The scale comparison bounds the cost of a pin at any height beyond
a fixed fraction of the shell radius. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

/-- Two-point weight from a site to its reflected image. -/
def pin (ν : CriticalState) (i : Fin 3) (x : Site) : ℝ :=
  spinCorrelation ν (reflectSite i x - x)

theorem pin_pos (ν : CriticalState) (i : Fin 3) (x : Site) : 0 < pin ν i x :=
  ν.hasEnergyBound.spinCorrelation_pos ν.selectionMMS _

theorem pin_eq_axial (ν : CriticalState) (i : Fin 3) (x : Site) :
    pin ν i x = axialCorrelation ν (2 * (x i).natAbs) := by
  have h (j : Fin 3) : ((reflectSite i x - x) j).natAbs =
      if j = i then 2 * (x i).natAbs else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [Pi.sub_apply, reflectSite_apply, Function.update_self, ↓reduceIte]
      omega
    · simp [reflectSite_apply, hj]
  unfold pin
  apply le_antisymm
  · simpa only [h, ↓reduceIte] using ν.spinCorrelation_le_axial (reflectSite i x - x) i
  · simpa only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
      ν.axial_le_spinCorrelation (reflectSite i x - x)

/-- A loss of a factor four in distance costs only a fixed factor in the
axial two-point function. -/
theorem exists_axial_factor (ν : CriticalState) :
    ∃ K : ℝ, 0 < K ∧ ∀ n t : ℕ, 0 < n → n ≤ 4 * t →
      axialCorrelation ν t ≤ K * axialCorrelation ν n := by
  obtain ⟨K, hK, hratio⟩ := ν.hasEnergyBound.exists_axial_lower_ratio ν.selectionMMS
  refine ⟨K * 4^2, by positivity, ?_⟩
  intro n t hn ht
  let r := min n t
  have hr : 0 < r := by omega
  have hr' : 0 < (r : ℝ) := by positivity
  have hnr : (n : ℝ) / r ≤ 4 := (div_le_iff₀ hr').mpr (by exact_mod_cast (show n ≤ 4*r by omega))
  refine (ν.axial_antitone (min_le_right n t)).trans ?_
  rw [← div_le_iff₀ (ν.hasEnergyBound.axial_pos ν.selectionMMS n)]
  exact (hratio r n hr (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnr 2) hK.le)

/-- Uniform bound in terms of the average over the shell's scale. -/
theorem exists_pin_le (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 8 * x i →
      pin ν i x ≤ C * (boxSusceptibility ν s / (s : ℝ)^3) := by
  obtain ⟨K, hK, hratio⟩ := exists_axial_factor ν
  refine ⟨K * 27, by positivity, ?_⟩
  intro s hs i x hx
  rw [pin_eq_axial]
  refine (hratio s _ hs (by omega)).trans ?_
  rw [mul_assoc, ← mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact ν.selectionMMS.axial_cube_le s hs

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
