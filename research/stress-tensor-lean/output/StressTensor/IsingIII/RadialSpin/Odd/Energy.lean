module

public import StressTensor.IsingIII.RadialSpin.Odd.Angular.Main
public import StressTensor.Separation.Angular
import UniqueCFT.Conformal.Radial.ParityPrimary
import UniqueCFT.Lattice.TwoPoint.Full
import Mathlib.Tactic.Linarith

/-! Spin bounds on the full spin-even radial spectrum. A nonzero
coefficient of weight at least m detects energy at least m + 1,
including for states which may have a descendant component. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial StressTensor.Separation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {m : ℕ} {x : Space μ}

theorem even_band (hm : 1 ≤ m) (hb : d < (m : ℝ) + 1)
    (he : UniqueCFT.Radial.Even hμ x) (hx : Mode hcf.1 d x) :
    x ∈ angularSpace hμ (m : ℝ) := by
  rcases lt_or_ge 0 d with hd | hd
  · exact even_angular hμ hcf hm hd hb he hx
  exact primary_band hμ hcf (by exact_mod_cast hm) hb
    (hx.primary_of_parity hμ (by linarith only [hd]) he
      (hx.invert_fixed hμ (by linarith only [hd]) he))

/-- A detected nonzero angular weight on a spin-even state.
The physical angle of the product of two mirrors is twice its parameter. -/
theorem even_energy (hm : 1 ≤ m) (he : UniqueCFT.Radial.Even hμ x)
    (hx : Mode hcf.1 d x) (F : Space μ →L[ℝ] ℝ) {j : ℤ} (hj : (m : ℝ) ≤ |(j : ℝ)|)
    (hf : extract j (fun t => (F (turn hμ 0 1 (t/2) x) : ℂ)) ≠ 0) :
    (m : ℝ) + 1 ≤ d := by
  by_contra! hb
  exact hf ((even_band hμ hcf hm hb he hx F).extract_zero hj)

/-- The energy of a would-be constant charge on a magnetic insertion
falls strictly below the spin bound, in every positive spin. -/
theorem magnetic_charge_band (hm : 1 ≤ m) (he : UniqueCFT.Radial.Even hμ x)
    (hx : Mode hcf.1 (Δ + m) x) : x ∈ angularSpace hμ (m : ℝ) := by
  obtain ⟨K, hK, _⟩ := hcf.2
  have hd := (UniqueCFT.TwoPoint.strict_dimension_bounds (ν := ν) hμ hcf.1 hK).2
  exact even_band hμ hcf hm (by linarith only [hd]) he hx

theorem magnetic_charge_zero (hm : 1 ≤ m) (he : UniqueCFT.Radial.Even hμ x)
    (hx : Mode hcf.1 (Δ + m) x) (F : Space μ →L[ℝ] ℝ) {j : ℤ}
    (hj : (m : ℝ) ≤ |(j : ℝ)|) :
    extract j (fun t => (F (turn hμ 0 1 (t/2) x) : ℂ)) = 0 :=
  (magnetic_charge_band hμ hcf hm he hx F).extract_zero hj

end StressTensor.IsingIII.RadialSpin.Odd
end
