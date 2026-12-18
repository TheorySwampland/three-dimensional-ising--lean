module

public import StressTensor.Route.Pair.Moving
public import StressTensor.Route.Forecast

/-! The centered moving-pair limits, expressed using the same ambient
vectors and radii as the fixed-dilation estimates. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open Primary.Frame (plus minus)
open Joint (ShellData MagneticFamily)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {D : ShellData μ}
    {h : ℕ → ℕ} {ρ t : ℝ}

theorem origin_forecast (w : Realization ν p a μ) (j : ℕ) (ρ : ℝ)
    {S T : Finset Site} {F : SpinConfiguration → ℝ}
    (hF : SpinLocal S F) (hG : SpinLocal T F) :
    Kernel.forecast w (fun _ => 0) ρ j (Kernel.lift w j (Mirror.reading ν hF)) =
      Kernel.lift w j (Mirror.forecast ν hG (ρ / a j)) := by
  have he : Mirror.reading ν hF = Mirror.reading ν hG :=
    Lp.ext ((Mirror.reading_ae ν hF).trans (Mirror.reading_ae ν hG).symm)
  rw [he]
  exact Kernel.lift_Q w j (ρ / a j) hG (Mirror.reading_ae ν hG)

variable (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (hv : MagneticFamily ν p μ z D.magnetic)
    (hh : Tendsto (fun j => a j * (h j : ℝ)) atTop (𝓝 t))
    (ht : 0 < t)

include hc hv hh ht

theorem origin_J (hρ : 4*t ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ) ^ 2 •
        Kernel.lift w j (Mirror.forecast ν (J_box (h j)) (ρ / a j))) atTop
      (𝓝 (bulkMap μ (D.pairForecast 0 (UniqueCFT.Radial.axis 0) t ρ -
        D.pairForecast 0 (UniqueCFT.Radial.axis 1) t ρ))) := by
  refine (tendsto_J w hc hv (Kernel.zero_center a) hh ht hρ).congr fun j => ?_
  exact congrArg ((z (a j) : ℝ) ^ 2 • ·)
    (origin_forecast w j ρ (J_local (h j) 0) (J_box (h j)))

theorem origin_Jface (hρ : 4*(Real.sqrt 2*t) ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ) ^ 2 •
        Kernel.lift w j (Mirror.forecast ν (Jface_box (h j)) (ρ / a j))) atTop
      (𝓝 (bulkMap μ (D.pairForecast 0 plus (Real.sqrt 2*t) ρ -
        D.pairForecast 0 minus (Real.sqrt 2*t) ρ))) := by
  refine (tendsto_Jface w hc hv (Kernel.zero_center a) hh ht hρ).congr fun j => ?_
  exact congrArg ((z (a j) : ℝ) ^ 2 • ·)
    (origin_forecast w j ρ (Jface_local (h j) 0) (Jface_box (h j)))

theorem norm_J (hρ : 4*t ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ) ^ 2 * ‖Mirror.forecast ν (J_box (h j)) (ρ / a j)‖)
      atTop (𝓝 ‖D.pairForecast 0 (UniqueCFT.Radial.axis 0) t ρ -
        D.pairForecast 0 (UniqueCFT.Radial.axis 1) t ρ‖) := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_pow, sq_abs,
    LinearIsometry.norm_map] using (origin_J w hc hv hh ht hρ).norm

theorem norm_Jface (hρ : 4*(Real.sqrt 2*t) ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ) ^ 2 * ‖Mirror.forecast ν (Jface_box (h j)) (ρ / a j)‖)
      atTop (𝓝 ‖D.pairForecast 0 plus (Real.sqrt 2*t) ρ -
        D.pairForecast 0 minus (Real.sqrt 2*t) ρ‖) := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_pow, sq_abs,
    LinearIsometry.norm_map] using (origin_Jface w hc hv hh ht hρ).norm

end StressTensor.Route
end
