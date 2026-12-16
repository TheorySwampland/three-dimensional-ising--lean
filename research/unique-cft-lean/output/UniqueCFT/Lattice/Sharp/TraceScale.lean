module

public import UniqueCFT.Lattice.Sharp.Dose
public import UniqueCFT.Lattice.TwoPoint.Profile
import IsingI.Moments

/-!
# Conversion from magnetic units to observation coordinates

An observation length approaching a strictly positive physical length
has a definite amplitude in field units. Only the axial two-point limit
is used. No scaling exponent is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open Overlap

/-- Multiply the normalized magnetic integral of one cell by this
factor to recover its noisy observation coordinate. -/
def traceFactor (ν : CriticalState) (p : NormalizationTest) (a ℓ : ℝ) (m : ℕ) :=
  amplitude ν ℓ * normalization ν p a / (a^3 * Real.sqrt m)

/-- Limiting factor for a cell of physical volume V. -/
def limitFactor (K : CorrelationKernel) (ρ V : ℝ) :=
  1 / Real.sqrt (ρ ^ 3 * radial K ρ * V)

variable {ν : CriticalState} {p : NormalizationTest}

theorem traceFactor_eq {a ℓ : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ)
    (hN : 0 < normalization ν p a) (m : ℕ) :
    traceFactor ν p a ℓ m = 1 / Real.sqrt
      ((a * ℓ)^3 * (axialCorrelation ν ⌊ℓ⌋₊ / normalization ν p a ^ 2) * (a^3 * (m : ℝ))) := by
  have hq := varianceScale_pos ν hℓ
  have h : (a * ℓ)^3 * (axialCorrelation ν ⌊ℓ⌋₊ / normalization ν p a ^ 2) * (a^3 * (m : ℝ)) =
      (a^3)^2 * varianceScale ν ℓ * (m : ℝ) / normalization ν p a ^ 2 := by
    unfold varianceScale
    ring
  rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq hN.le, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), traceFactor]
  change Real.sqrt (1 / varianceScale ν ℓ) * normalization ν p a / (a^3 * Real.sqrt m) = _
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

variable {a ℓ : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel}
    {ρ V : ℝ} {m : ℕ → ℕ}

theorem limitFactor_pos (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hρ : 0 < ρ) (hV : 0 < V) :
    0 < limitFactor K ρ V :=
  one_div_pos.mpr (Real.sqrt_pos.mpr
    (mul_pos (mul_pos (pow_pos hρ _) (TwoPoint.radial_pos hμ hK hρ)) hV))

/-- Both the observation length and the cell volume may vary. -/
theorem tendsto_traceFactor (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hρ : 0 < ρ) (hV : 0 < V)
    (hℓ : Tendsto (fun n => a n * ℓ n) atTop (𝓝 ρ))
    (hm : Tendsto (fun n => a n ^ 3 * (m n : ℝ)) atTop (𝓝 V)) :
    Tendsto (fun n => traceFactor ν p (a n) (ℓ n) (m n)) atTop (𝓝 (limitFactor K ρ V)) := by
  have hx : Tendsto (fun n => axialCorrelation ν ⌊ℓ n⌋₊ / normalization ν p (a n) ^ 2)
      atTop (𝓝 (radial K ρ)) := by
    refine (tendsto_axial_two_point hμ hK hρ hℓ).congr fun n => ?_
    rw [mul_div_cancel_left₀ _ (hμ.1.1 n).ne']
  have hpos := TwoPoint.radial_pos hμ hK hρ
  refine (tendsto_const_nhds.div (((hℓ.pow 3).mul hx).mul hm).sqrt
    (by positivity : Real.sqrt (ρ ^ 3 * radial K ρ * V) ≠ 0)).congr' ?_
  filter_upwards [IsingI.eventually_normalization_pos ν p hμ.1, hℓ.eventually_const_lt hρ]
    with n hn ht
  exact (traceFactor_eq (hμ.1.1 n) (pos_of_mul_pos_right ht (hμ.1.1 n).le) hn (m n)).symm

end UniqueCFT.Sharp

end
