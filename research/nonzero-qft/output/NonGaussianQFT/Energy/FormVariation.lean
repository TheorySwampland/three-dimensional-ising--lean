module

public import NonGaussianQFT.Energy.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Variational identities for the lattice energy

Transform two independent trial sources by the same scaled orthogonal
matrix as their two potentials. Taking suprema gives a weighted version
of the parallelogram identity for every real scalar. No maximizer or
completion of the space of sources is needed.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- The zero trial has value zero. Lean also assigns zero to the real
supremum of an unbounded family. -/
theorem energy_nonneg (ν : CriticalState) (v : Profile) : 0 ≤ energy ν v := by
  by_cases hb : BddAbove (Set.range fun u : Profile => 2 * dot u v - cov ν u u)
  · simpa [energy] using le_ciSup hb 0
  · rw [energy, Real.iSup_of_not_bddAbove hb]

namespace HasEnergyBound

variable {ν : CriticalState} (h : HasEnergyBound ν)
include h

/-- A single radius in the comparison suffices to bound all trial values
for a fixed potential. -/
theorem energy_isLUB (v : Profile) :
    IsLUB (Set.range fun u : Profile => 2 * dot u v - cov ν u u) (energy ν v) := by
  obtain ⟨C, _, hC⟩ := h
  refine isLUB_ciSup ⟨C * cost 1 v / boxSusceptibility ν 1, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hC 1 (by decide) u v

/-- Test the inverse energy with a finitely supported source. -/
theorem le_energy (u v : Profile) : 2 * dot u v - cov ν u u ≤ energy ν v :=
  (h.energy_isLUB v).1 ⟨u, rfl⟩

/-- It suffices to bound every trial source. -/
theorem energy_le {C : ℝ} {v : Profile} (hC : ∀ u, 2 * dot u v - cov ν u u ≤ C) :
    energy ν v ≤ C := by
  apply (h.energy_isLUB v).2
  rintro _ ⟨u, rfl⟩
  exact hC u

/-- The energy enjoys the same scale comparison as its trial values. -/
theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ v : Profile,
    energy ν v ≤ C * cost r v / boxSusceptibility ν r := by
  exact h.imp fun _ ⟨hpos, hC⟩ => ⟨hpos, fun r hr v => h.energy_le (fun u => hC r hr u v)⟩

theorem energy_zero : energy ν 0 = 0 := by
  obtain ⟨C, _, hC⟩ := h.upper
  apply le_antisymm _ (energy_nonneg ν 0)
  simpa [cost, gradientSq] using hC 1 (by decide) 0

/-- The source-potential pairing obeys Cauchy–Schwarz in the covariance
and inverse covariance energies, including when either is zero. -/
theorem dot_sq_le (u v : Profile) : dot u v ^ 2 ≤ cov ν u u * energy ν v := by
  have hn (t : ℝ) : 0 ≤ cov ν u u * (t * t) + (-2 * dot u v) * t + energy ν v := by
    have ht := h.le_energy (t • u) v
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ht
    linarith only [ht]
  have hd := discrim_le_zero hn
  unfold discrim at hd
  linarith only [hd]

/-- Rescale both the potential and its trial source. -/
theorem energy_smul (c : ℝ) (u : Profile) : energy ν (c • u) = c ^ 2 * energy ν u := by
  by_cases hc : c = 0
  · simp [hc, h.energy_zero]
  have lower (a : ℝ) (ha : a ≠ 0) (v : Profile) :
      a ^ 2 * energy ν v ≤ energy ν (a • v) := by
    rw [mul_comm, ← le_div_iff₀ (sq_pos_of_ne_zero ha)]
    apply h.energy_le
    intro x
    rw [le_div_iff₀ (sq_pos_of_ne_zero ha)]
    have ht := h.le_energy (a • x) (a • v)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ht
    linarith only [ht]
  refine le_antisymm ?_ (lower c hc u)
  have hu := lower c⁻¹ (inv_ne_zero hc) (c • u)
  rwa [inv_smul_smul₀ hc, inv_pow, inv_mul_le_iff₀ (sq_pos_of_ne_zero hc)] at hu

theorem energy_neg (u : Profile) : energy ν (-u) = energy ν u := by
  simpa using h.energy_smul (-1) u

private theorem sum_energy_le {u v : Profile} {C : ℝ}
    (hC : ∀ x y, (2 * dot x u - cov ν x x) + (2 * dot y v - cov ν y y) ≤ C) :
    energy ν u + energy ν v ≤ C := by
  refine le_sub_iff_add_le.mp (h.energy_le fun x => le_sub_comm.mpr (h.energy_le fun y => ?_))
  exact le_sub_iff_add_le'.mpr (hC x y)

private theorem transform_le (c : ℝ) (u v : Profile) :
    (c ^ 2 + 1) * (energy ν u + energy ν v) ≤
      energy ν (c • u + v) + energy ν (u - c • v) := by
  have hp : 0 < c ^ 2 + 1 := by positivity
  rw [mul_comm, ← le_div_iff₀ hp]
  apply h.sum_energy_le
  intro x y
  rw [le_div_iff₀ hp]
  have ht := add_le_add (h.le_energy (c • x + y) (c • u + v))
    (h.le_energy (x - c • y) (u - c • v))
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_eq_mul] at ht
  exact le_trans (le_of_eq (by ring)) ht

/-- The transformation on two trials squares to multiplication by
`c² + 1`, so the one-sided comparison is an equality. -/
theorem energy_transform (c : ℝ) (u v : Profile) :
    energy ν (c • u + v) + energy ν (u - c • v) =
      (c ^ 2 + 1) * (energy ν u + energy ν v) := by
  refine le_antisymm ?_ (h.transform_le c u v)
  have ht := h.transform_le c (c • u + v) (u - c • v)
  rw [show c • (c • u + v) + (u - c • v) = (c ^ 2 + 1) • u by module,
    show c • u + v - c • (u - c • v) = (c ^ 2 + 1) • v by module,
    h.energy_smul, h.energy_smul] at ht
  apply (mul_le_mul_iff_right₀ (show 0 < c ^ 2 + 1 by positivity)).mp
  exact ht.trans_eq (by ring)

/-- Parallelogram identity for the variational inverse covariance. -/
theorem parallelogram (u v : Profile) :
    energy ν (u + v) + energy ν (u - v) = 2 * (energy ν u + energy ν v) := by
  simpa only [one_smul, one_pow, one_add_one_eq_two] using h.energy_transform 1 u v

end HasEnergyBound
end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
