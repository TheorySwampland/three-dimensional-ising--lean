module

public import UniqueCFT.Lattice.Sharp.Array
public import UniqueCFT.Lattice.Overlap.Scale
import NonGaussianQFT.Mirror.MMS

/-!
# A fixed amplitude for an annular observation

Take the signal-to-noise coefficient to be the inverse square root of
the susceptibility scale at length ℓ. Each observed site has unit dose
at that scale. If the macroscopic radius is at most M times larger, the
dose there is bounded by M cubed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation UniqueCFT.Overlap

variable (ν : CriticalState) {ℓ R M : ℝ}

/-- Amplitude of the noisy report on each observed site. -/
def amplitude (ℓ : ℝ) := Real.sqrt (1 / varianceScale ν ℓ)

theorem amplitude_pos (hℓ : 0 < ℓ) : 0 < amplitude ν ℓ :=
  Real.sqrt_pos.mpr (one_div_pos.mpr (varianceScale_pos ν hℓ))

theorem amplitude_sq (hℓ : 0 < ℓ) : amplitude ν ℓ ^ 2 = 1 / varianceScale ν ℓ :=
  Real.sq_sqrt (one_div_pos.mpr (varianceScale_pos ν hℓ)).le

theorem amplitude_le (hℓ : 0 < ℓ) (hR : ℓ ≤ R) (hM : R ≤ M * ℓ) :
    amplitude ν ℓ ^ 2 ≤ M ^ 3 / varianceScale ν R := by
  rw [amplitude_sq ν hℓ, div_le_div_iff₀ (varianceScale_pos ν hℓ)
    (varianceScale_pos ν (hℓ.trans_le hR)), one_mul]
  exact (mul_le_mul (pow_le_pow_left₀ (hℓ.le.trans hR) hM 3)
    (ν.axial_antitone (Nat.floor_mono hR)) (axial_pos ν R).le
    (pow_nonneg ((hℓ.le.trans hR).trans hM) _)).trans_eq (by rw [mul_pow, mul_assoc]; rfl)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Orthogonal site directions before taking the cell projection. -/
def directions (ℓ : ℝ) (i : I) : EuclideanSpace ℝ I :=
  EuclideanSpace.single i (amplitude ν ℓ)

theorem directions_orthogonal (ℓ : ℝ) : Signal.Orthogonal (directions ν ℓ (I := I)) := by
  intro i j h
  simp [directions, EuclideanSpace.inner_single_left, h]

theorem norm_directions (hℓ : 0 < ℓ) (i : I) : ‖directions ν ℓ i‖ = amplitude ν ℓ := by
  rw [directions, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (amplitude_pos ν hℓ)]

variable {D : Finset Site} (a : I → ↥D)

theorem dose_eq (ha : Function.Injective a) (hℓ : 0 < ℓ) (i : I) :
    varianceScale ν ℓ * ‖siteArray a (directions ν ℓ) (a i)‖ ^ 2 = 1 := by
  rw [siteArray_at _ _ ha, norm_directions ν hℓ, amplitude_sq ν hℓ,
    mul_one_div, div_self (varianceScale_pos ν hℓ).ne']

theorem dose_le (ha : Function.Injective a) (hℓ : 0 < ℓ) (i : ↥D) :
    varianceScale ν ℓ * ‖siteArray a (directions ν ℓ) i‖ ^ 2 ≤ 1 := by
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j, rfl⟩ := hi
    exact (dose_eq ν a ha hℓ j).le
  · simp [siteArray_zero a _ hi]

end UniqueCFT.Sharp

end
