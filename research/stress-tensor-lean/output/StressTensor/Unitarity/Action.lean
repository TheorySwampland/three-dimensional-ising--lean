module

public import StressTensor.Unitarity.Tensor
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Infinitesimal action in each Cartesian plane on the radial tensor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The infinitesimal rotation in the (i,j) plane on a single index. -/
def slot (i j k : Fin 3) (V : Fin 3 → E) : E :=
  if k = i then V j else if k = j then -V i else 0

namespace ShearOrbit

variable {A : Angular E} {u : E} (h : ShearOrbit A u)

theorem reduced (A : Angular E) (u : E) :
    A.tensor u = ![![(1/3:ℝ) • (-A.X u - A.Y (A.Z u)), u, A.Z u],
    ![u, (1/3:ℝ) • ((2:ℝ) • A.X u - A.Y (A.Z u)), A.Y u],
    ![A.Z u, A.Y u, (1/3:ℝ) • ((2:ℝ) • A.Y (A.Z u) - A.X u)]] := by
  have he : A.Z (A.Y u) = A.Y (A.Z u) - A.X u := by
    rw [sub_eq_iff_eq_add.mp (A.YZ u), add_sub_cancel_left]
  have h1 : A.X u - A.Z (A.Y u) = (2:ℝ) • A.X u - A.Y (A.Z u) := by rw [he]; module
  have h2 : A.Y (A.Z u) + A.Z (A.Y u) = (2:ℝ) • A.Y (A.Z u) - A.X u := by rw [he]; module
  rw [Angular.tensor, h1, h2]

include h

theorem xyz : A.X (A.Y (A.Z u)) = -(2:ℝ) • u := by
  rw [sub_eq_iff_eq_add.mp (A.XY (A.Z u)), h.zz, h.xz, h.yy]
  module

theorem X_action (k l : Fin 3) : A.X (A.tensor u k l) =
    slot 0 1 k (fun r => A.tensor u r l) + slot 0 1 l (A.tensor u k) := by
  rw [reduced]
  fin_cases k <;> fin_cases l <;> simp [slot, h.xx, h.xy, h.xz, h.xyz] <;> module

theorem Y_action (k l : Fin 3) : A.Y (A.tensor u k l) =
    slot 0 2 k (fun r => A.tensor u r l) + slot 0 2 l (A.tensor u k) := by
  rw [reduced]
  fin_cases k <;> fin_cases l <;> simp [slot, h.yy, h.yx, h.yyz] <;> module

theorem Z_action (k l : Fin 3) : A.Z (A.tensor u k l) =
    slot 1 2 k (fun r => A.tensor u r l) + slot 1 2 l (A.tensor u k) := by
  have he : A.Z (A.Y u) = A.Y (A.Z u) - A.X u := by
    rw [sub_eq_iff_eq_add.mp (A.YZ u), add_sub_cancel_left]
  rw [reduced]
  fin_cases k <;> fin_cases l <;> simp [slot, h.zz, h.zx, h.zyz, he] <;> module

end ShearOrbit

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ)

theorem rotation_action (u : prim hμ hcf.1 d) (h : Shear.Sector hμ u.val) (hd : d ≤ 3)
    (i j k l : Fin 3) (hij : i < j) :
    J hμ hcf d i j ((rotations hμ hcf d).tensor u k l) =
      slot i j k (fun r => (rotations hμ hcf d).tensor u r l) +
      slot i j l ((rotations hμ hcf d).tensor u k) := by
  have ho := sector_orbit hμ hcf u h hd
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · exact ho.X_action k l
  · exact ho.Y_action k l
  · exact ho.Z_action k l

end StressTensor.Unitarity
end
