module

public import UniqueCFT.Conformal.Radial.Functional
public import UniqueCFT.Conformal.Radial.Affine
public import UniqueCFT.Analysis.Quadrature.Cube
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The physical insertion table in a cube of side N. The m-th
density is first transferred to a sphere covering its support. After
magnification that sphere has radius 10(m+1)/N. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation Rigidity.Quadrature
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def packetRadius (m : ℕ) : ℝ := 10*((m:ℝ)+1)

theorem packetRadius_one (m : ℕ) : 1 ≤ packetRadius m := by
  unfold packetRadius
  linarith only [Nat.cast_nonneg (α := ℝ) m]

theorem packetRadius_pos (m : ℕ) : 0 < packetRadius m := zero_lt_one.trans_le (packetRadius_one m)

/-- Absolute summability with a polynomial weight. -/
def Decays {μ : FieldLaw} (w : ℕ → Space μ) : Prop :=
  Summable (fun m => (packetRadius m)^8 * ‖w m‖)

namespace LocalFunctional

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : LocalFunctional μ F ρ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)

def packet (N m : ℕ) (w : Space μ) : F :=
  ∑ i : Fin 3 → Fin N, h.value (place hμ hs (node i) (packetRadius m / N) w.val)

def table (N : ℕ) (w : ℕ → Space μ) : F :=
  ∑ m ∈ Finset.range (Nat.sqrt N), h.packet hμ hs N m (w m)

end LocalFunctional
end UniqueCFT.Radial
end
