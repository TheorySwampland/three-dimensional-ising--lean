module

public import NonGaussianQFT.Annulus.MassGeometry
public import NonGaussianQFT.Annulus.MovePin
import NonGaussianQFT.Sliding.Actual

/-! Moving the center by a small displacement preserves the separation of
each shell from the plane. The sliding estimate then converts its weighted
pin cost to a ratio of radii. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

/-- The whole shell stays at height at least one eighth of the outer radius. -/
theorem height_sites_sub {s r : ℕ} {i : Fin 3} {x z w : Site}
    (hx : (s : ℤ) ≤ 4 * x i) (hr : 128 * r ≤ s) (hz : 128 * latticeRadius z ≤ s)
    (hw : w ∈ sites (x - z) r) : (s : ℤ) ≤ 8 * w i := by
  have hi : (z i).natAbs ≤ latticeRadius z :=
    Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)
  have hw' : (w i - (x i - z i)).natAbs ≤ latticeRadius (w - (x - z)) :=
    Finset.le_sup (f := fun j => ((w - (x - z)) j).natAbs) (Finset.mem_univ i)
  have hm := (radius_sites hw).2
  omega

/-- The pin probability costs at most a constant times the mean correlation
on scale `s`, while the shell has total weight at most a constant times
`r^3 / χ(r)`. Sliding between the two scales leaves a single factor `r/s`. -/
theorem exists_shell_pin_le (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s r : ℕ, 0 < r → r ≤ s → ∀ (i : Fin 3) (x : Site),
      (∀ w ∈ sites x r, (s : ℤ) ≤ 8 * w i) →
      (∑ w ∈ sites x r, weight ν x r w * pin ν i w) ≤ C * ((r : ℝ) / s) := by
  obtain ⟨A, hA, hpin⟩ := exists_pin_le ν
  obtain ⟨B, hB, hmass⟩ := exists_weight_sum_le ν
  obtain ⟨K, hK, hslide⟩ := ν.selectionSlidingInfrared
  refine ⟨A * B * K, by positivity, ?_⟩
  intro s r hr hrs i x hheight
  have hs := hr.trans_le hrs
  have hr' : 0 < (r : ℝ) := by positivity
  have hs' : 0 < (s : ℝ) := by positivity
  have hχr := ν.boxSusceptibility_pos r
  have hχs := ν.boxSusceptibility_pos s
  calc
    _ ≤ ∑ w ∈ sites x r, weight ν x r w * (A * (boxSusceptibility ν s / (s : ℝ)^3)) :=
      Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
        (hpin s hs i w (hheight w hw)) (weight_nonneg _ _ _ _)
    _ = (∑ w ∈ sites x r, weight ν x r w) * (A * (boxSusceptibility ν s / (s : ℝ)^3)) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ B * (r : ℝ)^3 / boxSusceptibility ν r * (A * (boxSusceptibility ν s / (s : ℝ)^3)) :=
      mul_le_mul_of_nonneg_right (hmass x r hr) (by positivity)
    _ = B * (r : ℝ)^3 / boxSusceptibility ν r * (A / s) *
        (boxSusceptibility ν s / (s : ℝ)^2) := by field_simp
    _ ≤ B * (r : ℝ)^3 / boxSusceptibility ν r * (A / s) *
        (K * (boxSusceptibility ν r / (r : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (hslide s r hr hrs) (by positivity)
    _ = A * B * K * ((r : ℝ) / s) := by field_simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
