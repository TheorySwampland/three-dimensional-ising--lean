module

public import StressTensor.Local.Screen.Array
public import UniqueCFT.Lattice.Sharp.Array
public import UniqueCFT.Lattice.Mixing.Covariance

/-! Pointwise finite-volume bounds. Clearing the two density denominators
keeps the passage to the critical state independent of any inverse moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Mixing UniqueCFT.Observation UniqueCFT.Overlap
open IsingI.Harnack (coupling)

variable (D : Finset Site) (b : Site → ℝ) (o : Site) (r R : ℕ)

/-- Log odds between the two surfaces of the annulus, in the finite posterior. -/
def cost (n : ℕ) (y : Affine.Space D) : ℝ :=
  bandCost (box n) o r R (Gibbs.field id (sensor D b n) y)

theorem measurable_cost (n : ℕ) : Measurable (cost D b o r R n) :=
  (Sharp.measurable_cost (box n) o r R).comp (Sharp.measurable_field id _)

theorem cost_nonneg (hr : r < R) (n : ℕ) (y : Affine.Space D) :
    0 ≤ cost D b o r R n y :=
  bandCost_nonneg o hr _

theorem cost_congr (hr : r < R) {b' : Site → ℝ} {y y' : Affine.Space D}
    (he : ∀ j : ↥D, r < latticeRadius (j.val - o) → latticeRadius (j.val - o) < R →
      b j.val * y j = b' j.val * y' j) (n : ℕ) :
    cost D b o r R n y = cost D b' o r R n y' := by
  apply bandCost_local o hr
  intro i hi hi'
  rw [field_id, field_id]
  by_cases h : i.val ∈ D
  · rw [sensor, sensor, dite_eq_left h, dite_eq_left h,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simpa only [starRingEnd_apply, star_trivial, mul_comm] using he ⟨i.val, h⟩ hi hi'
  · rw [sensor, sensor, dite_eq_right h, dite_eq_right h, inner_zero_left, inner_zero_left]

/-- Report density from the finite free system. -/
def boxDensity (n : ℕ) : Affine.Space D → ℝ :=
  Mixture.density (Gibbs.gridPrior (box n)) (inputSignal (sensor D b n))

theorem boxDensity_pos (n : ℕ) (y : Affine.Space D) : 0 < boxDensity D b n y :=
  Mixture.density_pos _ _ (Gibbs.gridPrior_nonneg _) (Gibbs.gridPrior_sum _) _

/-- A spin reading multiplied by the likelihood and integrated under the free prior. -/
def weighted (n : ℕ) (y : Affine.Space D) (F : SpinConfiguration → ℝ) : ℝ :=
  Mixture.density (Gibbs.gridPrior (box n) * restrictSpin n F) (inputSignal (sensor D b n)) y

theorem mean_eq (n : ℕ) (y : Affine.Space D) (F : SpinConfiguration → ℝ) :
    DSS.average (coupling (graph (box n))) (Gibbs.field id (sensor D b n) y) (restrictSpin n F) =
      weighted D b n y F / boxDensity D b n y := by
  have h := Gibbs.mean_eq (coupling (graph (box n))) 0 id (separate D b n).orthogonal y
    (restrictSpin n F)
  rw [zero_add, Mixture.mean_eq_div, Pi.div_apply] at h
  exact h.symm

private theorem clear_density {u v w s t z e : ℝ} (hz : 0 < z)
    (h : |u / z - v / z * (w / z)| ≤ e * (s / z) * (t / z)) :
    |u * z - v * w| ≤ e * s * t := by
  have hu : u / z - v / z * (w / z) = (u * z - v * w) / (z * z) := by
    rw [sub_div, mul_div_mul_right _ _ hz.ne', ← div_mul_div_comm]
  rw [hu, abs_div, abs_of_pos (mul_pos hz hz), ← mul_div_assoc e s z,
      div_mul_div_comm] at h
  exact (div_le_div_iff_of_pos_right (mul_pos hz hz)).mp h

variable {o r R} {I T : Finset Site} {L : ℝ}

theorem finite_bound (hr : r < R)
    (hI : ∀ x ∈ I, latticeRadius (x - o) ≤ r)
    (hT : ∀ x ∈ T, R ≤ latticeRadius (x - o))
    (n : ℕ) (y : Affine.Space D) (hL : cost D b o r R n y ≤ L)
    {F G : SpinConfiguration → ℝ} (hF : SpinLocal I F) (hG : SpinLocal T G) :
    |weighted D b n y (fun σ => F σ * G σ) * boxDensity D b n y -
      weighted D b n y F * weighted D b n y G| ≤
      Real.exp L * cost D b o r R n y * weighted D b n y (fun σ => |F σ|) *
        weighted D b n y (fun σ => |G σ|) := by
  have hx := Sharp.odds_le_cost (D := box n) (o := o) hr (Finset.Subset.refl _)
    (Finset.Subset.refl _) (Gibbs.field id (sensor D b n) y) hL
  have hc := covariance_of_crossRatio hx (le_add_of_nonneg_right
    (mul_nonneg (Real.exp_pos L).le (cost_nonneg D b o r R hr n y)))
    (hF.restrict_inside hI n) (hG.restrict_outside hT n)
  rw [add_sub_cancel_left] at hc
  apply clear_density (boxDensity_pos D b n y)
  rw [← mean_eq, ← mean_eq, ← mean_eq, ← mean_eq, ← mean_eq]
  exact hc

end StressTensor.Local.Screen
end
