module

public import NonGaussianQFT.Cutoff.Cover
public import NonGaussianQFT.Cutoff.Orthogonal
public import NonGaussianQFT.Cutoff.Share

/-! Deterministic energy of the part of a tent filled by the annular construction.
The bound is a weighted sum of the actual numbers of selected sites. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- The energy price of a site at step `j` uses the radius of the next shell.
The layer weights use the same index, including the shift by one. -/
theorem exists_fill_cost_le (ν : CriticalState) {C₀ : ℝ} (h₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ d t N : ℕ, 2 ≤ d → 0 < t → ∀ L : ℝ, 1 ≤ L → L ≤ 2 →
      let s := rad d t N 0
      let w := (d : ℝ)^24 * L
      (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤ C₀ * w^j * boxSusceptibility ν (rad d t N j)) →
      ∀ (n : ℕ) (α T : ℝ) (a : Site) (A : Finset Site),
        energy ν (fill (shift a (tent s)) (layer ν d t N n α a A) T N) ≤
          K / T^2 / boxSusceptibility ν s * ∑ j ∈ Finset.range N,
            w^(j+1) * ((rad d t N (j+1) : ℝ)^3 / boxSusceptibility ν (rad d t N (j+1))) *
              ((selected ν d t N n α a A j).card : ℝ) := by
  obtain ⟨B, hB, ho⟩ := exists_energy_sum_le ν C₀ h₀
  obtain ⟨D, hD, hp⟩ := exists_piece_cost_le
  obtain ⟨F, hF, hc⟩ := exists_cost_cover ν
  refine ⟨B * D * F, by positivity, ?_⟩
  intro d t N hd ht L hL hL' s w hrec n α T a A
  let b := layer ν d t N n α a A
  let Y := fun j => (rad d t N (j+1) : ℝ)^3 / boxSusceptibility ν (rad d t N (j+1))
  let M := fun j => ((selected ν d t N n α a A j).card : ℝ)
  have hw : 0 < w := mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (zero_lt_one.trans_le hL)
  have hχ := ν.boxSusceptibility_pos s
  have hsum :
      (∑ j ∈ Finset.range N, w^(j+1) * cost (rad d t N (j+1)) (b j)) ≤
        F * ∑ j ∈ Finset.range N, w^(j+1) * Y j * M j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hr := rad_pos (by omega : 0 < d) ht N (j+1)
    calc
      _ ≤ w^(j+1) * (F * Y j * M j) :=
        mul_le_mul_of_nonneg_left (hc _ hr _) (by positivity)
      _ = _ := by ring
  have hb : ∀ j < N, ∀ x, 0 ≤ b j x := fun _ _ _ => cover_nonneg _ _ _ _
  rw [fill, ν.hasEnergyBound.energy_smul]
  calc
    _ ≤ T⁻¹^2 * (B / boxSusceptibility ν s *
        ∑ j ∈ Finset.range N, w^(j+1) * cost (rad d t N (j+1))
          (piece (shift a (tent s)) b T j)) :=
      mul_le_mul_of_nonneg_left (ho d t N hd ht L hL hL' hrec _) (sq_nonneg _)
    _ ≤ T⁻¹^2 * (B / boxSusceptibility ν s *
        (D * (F * ∑ j ∈ Finset.range N, w^(j+1) * Y j * M j))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hp d t N hd ht L hL hL' a b T hb).trans (mul_le_mul_of_nonneg_left hsum hD.le))
        (by positivity)) (sq_nonneg _)
    _ = _ := by dsimp only [Y, M]; rw [inv_pow]; ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
