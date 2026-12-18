module
public import StressTensor.Route.Pair.Inner

/-! Moving magnetic tests translated from the centered template. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open Joint (ShellData MagneticFamily layer_tendsto layer)
open Primary.Frame (plus minus)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {D : ShellData μ}
    {o : ℕ → Site} {h : ℕ → ℕ} {ρ t : ℝ} {x : Point 2}

theorem reading_congr (ν : CriticalState) {S T : Finset Site} {F G : SpinConfiguration → ℝ}
    (hF : SpinLocal S F) (hG : SpinLocal T G) (he : F = G) :
    Mirror.reading ν hF = Mirror.reading ν hG := by
  subst G
  exact Lp.ext ((Mirror.reading_ae ν hF).trans (Mirror.reading_ae ν hG).symm)

theorem tendsto_shift_J (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (hv : MagneticFamily ν p μ z D.magnetic)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    (hh : Tendsto (fun j => a j * (h j : ℝ)) atTop (𝓝 t))
    (ht : 0 < t) (hρ : 4*t ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ)^2 • Kernel.forecast w o ρ j
        (Kernel.lift w j (Mirror.reading ν ((J_box (h j)).shift (o j))))) atTop
      (𝓝 (bulkMap μ (D.pairForecast x (UniqueCFT.Radial.axis 0) t ρ -
        D.pairForecast x (UniqueCFT.Radial.axis 1) t ρ))) := by
  refine (tendsto_J w hc hv ho hh ht hρ).congr fun j => ?_
  rw [reading_congr ν ((J_box (h j)).shift (o j)) (J_local (h j) (o j)) (shift_J _ _)]

theorem tendsto_shift_Jface (w : Realization ν p a μ) (hc : Kernel.Cubic w)
    (hv : MagneticFamily ν p μ z D.magnetic)
    (ho : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x))
    (hh : Tendsto (fun j => a j * (h j : ℝ)) atTop (𝓝 t))
    (ht : 0 < t) (hρ : 4*(Real.sqrt 2*t) ≤ ρ) :
    Tendsto (fun j => (z (a j) : ℝ)^2 • Kernel.forecast w o ρ j
        (Kernel.lift w j (Mirror.reading ν ((Jface_box (h j)).shift (o j))))) atTop
      (𝓝 (bulkMap μ (D.pairForecast x plus (Real.sqrt 2*t) ρ -
        D.pairForecast x minus (Real.sqrt 2*t) ρ))) := by
  refine (tendsto_Jface w hc hv ho hh ht hρ).congr fun j => ?_
  rw [reading_congr ν ((Jface_box (h j)).shift (o j)) (Jface_local (h j) (o j))
    (shift_Jface _ _)]

namespace Pair

theorem unit_axis (ha : IsVanishingMesh a) :
    Tendsto (fun j => latticePoint (a j) (axis (⌊1/a j⌋₊ : ℤ))) atTop
      (𝓝 (UniqueCFT.Radial.axis 2)) := by
  have h := UniqueCFT.tendsto_floor_distance ha (show (0:ℝ) < 1 from one_pos)
    (v := fun _ => 1) tendsto_const_nhds
  simpa only [axis, one_smul] using along_axis (h := fun j => ⌊1 / a j⌋₊) h 2

theorem eventually_separated (ha : IsVanishingMesh a) (hρ : 0 < ρ) (hsep : 2*ρ < 1) :
    ∀ᶠ j in atTop, 2 * (⌊ρ / a j⌋₊ + 1) ≤ ⌊1 / a j⌋₊ := by
  filter_upwards [((layer_tendsto ha hρ).const_mul 2).eventually_le_const hsep] with j hj
  apply Nat.le_floor
  rw [le_div_iff₀' (ha.1 j), Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
  exact hj

theorem eventually_inside (ha : IsVanishingMesh a) (hρ : 0 < ρ) (m : ℕ) :
    ∀ᶠ j in atTop, m ≤ ⌊ρ / a j⌋₊ := by
  have ht : Tendsto (fun j => a j * (m : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha.2.mul_const (m : ℝ)
  filter_upwards [ht.eventually_le_const hρ] with j hj
  exact Nat.le_floor ((le_div_iff₀' (ha.1 j)).mpr hj)

end Pair
end StressTensor.Route
end
