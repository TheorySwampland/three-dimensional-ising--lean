module

public import UniqueCFT.Conformal.Radial.MarkWardCenter
public import UniqueCFT.Conformal.Radial.FactorGeometry
import Mathlib.Tactic.Ring

/-! The finite special conformal displacement is inversion, translation
and inversion. The product of the two sixth powers at an insertion
is the third power of the polynomial denominator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Rigidity.Ward
open scoped Topology

variable {ι : Type*} {b z : Position}

theorem turn_length (hz : z ≠ 0) (b : Position) :
    sqLength z * sqLength (Kelvin.inv z - b) = specialDenom b z := by
  rw [←radius_sq (Kelvin.inv z - b),radius_sub,radius_sq,Factor.distance hz,
    specialDenom,specialDenom,dotProduct_comm z b,mul_comm (sqLength z)]

theorem turn_off (hz : z ≠ 0) (hd : 0 < specialDenom b z) :
    Kelvin.inv z - b ≠ 0 := by
  intro he
  rw [←turn_length hz,he] at hd
  simp [sqLength] at hd

theorem turn_point (hz : z ≠ 0) (b : Position) :
    Kelvin.inv (Kelvin.inv z - b) = specialMap b z := by
  have hp := (sqLength_pos hz).ne'
  rw [Kelvin.inv,radius_sq,specialMap,←turn_length hz,mul_inv,smul_sub,smul_sub,smul_smul]
  rw [show (sqLength z)⁻¹ * (sqLength (Kelvin.inv z - b))⁻¹ * sqLength z =
      (sqLength (Kelvin.inv z - b))⁻¹ by
    rw [mul_comm _ (sqLength z),mul_inv_cancel_left₀ hp]]
  rw [←smul_smul,smul_comm]
  exact congrArg (fun v => v - (sqLength (Kelvin.inv z - b))⁻¹ • b) (by rw [Kelvin.inv,radius_sq])

theorem turn_weight (hz : z ≠ 0) (b : Position) :
    radius (Kelvin.inv z - b)^6 * radius z^6 = specialDenom b z ^ 3 := by
  rw [←turn_length hz,mul_pow,←radius_sq,←radius_sq,←pow_mul,←pow_mul,mul_comm]

def reflected (x : Rigidity.Profile.Config ι) : Rigidity.Profile.Config ι :=
  fun k => Kelvin.inv (Rigidity.Profile.place x k.1) k.2

theorem turn_reflected (Y : Velocity) (t : ℝ) {x : Rigidity.Profile.Config ι}
    (hn : ∀ j, Rigidity.Profile.place x j ≠ 0) :
    turn Y t x = reflected (translated (reflected x) (-(t • (-Y.b)))) := by
  funext j
  change specialMap _ _ _ =
    Kelvin.inv (Kelvin.inv (Rigidity.Profile.place x j.1) + -(t • (-Y.b))) j.2
  rw [← sub_eq_add_neg,turn_point (hn j.1)]

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι] {x : Rigidity.Profile.Config ι}

theorem reflected_separated (hx : x ∈ (Rigidity.Profile.separation ι).region) :
    reflected x ∈ (Rigidity.Profile.separation ι).region := by
  obtain ⟨i,j,hij,he⟩ := Rigidity.Profile.least_eq (reflected x)
  change 0 < Rigidity.Profile.least (reflected x)
  rw [he,dist_pos]
  change Kelvin.inv (Rigidity.Profile.place x i) ≠ Kelvin.inv (Rigidity.Profile.place x j)
  apply Kelvin.inv_bijective.injective.ne
  apply dist_pos.mp
  exact lt_of_lt_of_le (show 0 < (Rigidity.Profile.separation ι).val x from hx)
    ((Rigidity.Profile.le_separation_iff (x := x)).mp le_rfl i j hij)

end UniqueCFT.Radial.Mark
end
