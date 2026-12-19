module

public import StressTensor.IsingIII.RealTime.Form
public import UniqueCFT.Conformal.Transfer.TimeAnalytic
import Mathlib.Tactic.Ring

/-! Complex time in the right half-plane. With this orientation the
imaginary axis at it acts by the real-time translation at minus t. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join)
open scoped InnerProductSpace ComplexConjugate Topology

/-- The analytic continuation of the original energy semigroup. -/
def E (R : WightmanFamily 2) (w : ℂ) : GNS.space R →L[ℂ] GNS.space R :=
  continuation (spectrum R) (w * Complex.I)

variable {R : WightmanFamily 2} {s : ℝ} {w v : ℂ}

theorem E_real (s : ℝ) (x : GNS.space R) :
    E R s x = (timeHeat R).T s x := rfl

theorem E_zero (x : GNS.space R) : E R 0 x = x := by
  rw [E, zero_mul, continuation_zero]

theorem E_contract (w : ℂ) (x : GNS.space R) : ‖E R w x‖ ≤ ‖x‖ :=
  continuation_contract (spectrum R) _ x

theorem E_add (hw : 0 ≤ w.re) (hv : 0 ≤ v.re) (x : GNS.space R) :
    E R (w+v) x = E R w (E R v x) := by
  rw [E, add_mul]
  exact continuation_add (spectrum R) (by simpa using hw) (by simpa using hv) x

theorem E_imag (t : ℝ) (x : GNS.space R) :
    E R (t * Complex.I) x = (evolution R).U (-t) x := by
  rw [E, mul_assoc, Complex.I_mul_I, mul_neg_one, ← Complex.ofReal_neg, continuation_real]

theorem E_line' (hs : 0 ≤ s) (t : ℝ) (x : GNS.space R) :
    E R ((s : ℂ) + t * Complex.I) x = (timeHeat R).T s ((evolution R).U (-t) x) := by
  rw [E_add (by simpa using hs) (by simp), E_imag, E_real]

theorem E_line (hs : 0 ≤ s) (t : ℝ) (x : GNS.space R) :
    E R ((s : ℂ) + t * Complex.I) x = (evolution R).U (-t) ((timeHeat R).T s x) := by
  rw [E_line' hs, (timeHeat R).commute _ hs]

theorem E_split (hw : 0 ≤ w.re) (x : GNS.space R) :
    E R w x = (evolution R).U (-w.im) ((timeHeat R).T w.re x) := by
  simpa only [Complex.re_add_im] using E_line hw w.im x

theorem E_inner (hs : 0 ≤ s) (x y : GNS.space R) :
    ⟪x,E R s y⟫_ℂ = ⟪(timeHeat R).T s x,y⟫_ℂ :=
  (heat_inner (spectrum R) hs x y).symm

theorem E_apply {g : ℂ → ℂ} {f : ℂ → GNS.space R}
    (hg : DifferentiableAt ℂ g w) (hf : DifferentiableAt ℂ f w) (hp : 0 < (g w).re) :
    DifferentiableAt ℂ (fun z => E R (g z) (f z)) w :=
  Wick.axis_apply (axis R Diamond.time time_future) (hg.mul_const Complex.I) hf (by simpa using hp)

end StressTensor.IsingIII.RealTime.Transverse
end
