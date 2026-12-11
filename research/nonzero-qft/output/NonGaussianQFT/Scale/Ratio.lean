module

public import NonGaussianQFT.Scale.Surface
public import NonGaussianQFT.Scale.RatioPoint

/-! Uniform scale comparisons for critical susceptibility and two-point
functions, obtained from the surface estimate and the MMS inequalities. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound

variable {ν : CriticalState} (h : HasEnergyBound ν) (m : SelectionMMS ν)
include h m

/-- Susceptibility per unit radius increases up to a uniform constant. -/
theorem exists_susceptibility_linear_ratio :
    ∃ K : ℝ, 0 < K ∧ ∀ t R : ℕ, 0 < t → t ≤ R →
      boxSusceptibility ν t / (t : ℝ) ≤ K * (boxSusceptibility ν R / (R : ℝ)) :=
  m.exists_susceptibility_linear_ratio (h.exists_surface_bound m)

/-- The axial value controls the average over the entire cube of that radius. -/
theorem exists_susceptibility_le_axial :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R →
      boxSusceptibility ν R ≤ K * (R : ℝ)^3 * axialCorrelation ν R :=
  m.exists_susceptibility_le_axial (h.exists_surface_bound m)

/-- The same comparison holds at every point in the cube. -/
theorem exists_susceptibility_le_spinCorrelation :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R → ∀ x ∈ box R,
      boxSusceptibility ν R ≤ K * (R : ℝ)^3 * spinCorrelation ν x :=
  m.exists_susceptibility_le_spinCorrelation_of_axial (h.exists_susceptibility_le_axial m)

theorem spinCorrelation_pos (x : Site) : 0 < spinCorrelation ν x :=
  m.spinCorrelation_pos_of_axial (h.exists_susceptibility_le_axial m) x

theorem axial_pos (R : ℕ) : 0 < axialCorrelation ν R := h.spinCorrelation_pos m _

/-- The sliding infrared estimate bounds the growth of radius times the
axial correlation. -/
theorem exists_axial_upper (hIR : SelectionSlidingInfrared ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ r t : ℕ, 0 < r → r ≤ t →
      (t : ℝ) * axialCorrelation ν t ≤ K * ((r : ℝ) * axialCorrelation ν r) :=
  m.exists_axial_upper_of_axial (h.exists_susceptibility_le_axial m) hIR

/-- The surface argument bounds the decrease of squared radius times the
axial correlation. -/
theorem exists_axial_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ r t : ℕ, 0 < r → r ≤ t →
      (r : ℝ)^2 * axialCorrelation ν r ≤ K * ((t : ℝ)^2 * axialCorrelation ν t) :=
  m.exists_axial_lower_of_ratio (h.exists_susceptibility_le_axial m)
    (h.exists_susceptibility_linear_ratio m)

theorem exists_axial_upper_ratio (hIR : SelectionSlidingInfrared ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ r t : ℕ, 0 < r → r ≤ t →
      axialCorrelation ν t / axialCorrelation ν r ≤ K * ((r : ℝ) / t) := by
  obtain ⟨K, hK, hc⟩ := h.exists_axial_upper m hIR
  refine ⟨K, hK, ?_⟩
  intro r t hr ht
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (hr.trans_le ht)
  rw [← mul_div_assoc, div_le_div_iff₀ (h.axial_pos m r) ht']
  linarith only [hc r t hr ht]

theorem exists_axial_lower_ratio :
    ∃ K : ℝ, 0 < K ∧ ∀ r t : ℕ, 0 < r → r ≤ t →
      axialCorrelation ν r / axialCorrelation ν t ≤ K * ((t : ℝ) / r)^2 := by
  obtain ⟨K, hK, hc⟩ := h.exists_axial_lower m
  refine ⟨K, hK, ?_⟩
  intro r t hr ht
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (h.axial_pos m t) (sq_pos_of_pos hr')]
  linarith only [hc r t hr ht]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound
