module

public import UniqueCFT.Conformal.Pressure.Upper.Orbit
public import UniqueCFT.Conformal.FiniteChain.Extension
public import UniqueCFT.Conformal.FiniteChain.CornerScore

/-! A single two-by-two support compression for a vector and the
reference vacuum. Left and right matrix units determine the two
physical relative orbits, even for a vector of deficient support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

abbrev Pair (H : Type*) := Carrier 2 H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Ω ψ : H)

/-- The physical copy in coordinate `(i,j)`. -/
def slot (i j : Fin 2) : H →L[ℂ] Pair H := (put i).comp (put j)

omit [CompleteSpace H] in
theorem slot_apply (i j : Fin 2) (x : H) : slot i j x = put i (put j x) := rfl

omit [CompleteSpace H] in
theorem norm_slot (i j : Fin 2) (x : H) : ‖slot i j x‖ = ‖x‖ := by
  rw [slot_apply, put_norm, put_norm]

def source : Pair H := slot 0 0 Ω + slot 1 1 ψ

abbrev corner := Support.corner (algebra 2 M) (source Ω ψ)

abbrev K := (corner M Ω ψ).K

abbrev S := standard (corner M Ω ψ).cyclic (corner M Ω ψ).dual

def project (i j : Fin 2) : K M Ω ψ →L[ℂ] H :=
  (PiLp.proj 2 (fun _ : Fin 2 => H) j).comp
    ((PiLp.proj 2 (fun _ : Fin 2 => Aux 2 H) i).comp (K M Ω ψ).toSubmodule.subtypeL)

theorem project_apply (i j : Fin 2) (v : K M Ω ψ) : project M Ω ψ i j v = v.val i j := rfl

theorem project_contract (i j : Fin 2) (v : K M Ω ψ) : ‖project M Ω ψ i j v‖ ≤ ‖v‖ :=
  (PiLp.norm_apply_le (v.val i) j).trans (PiLp.norm_apply_le v.val i)

def left (i j : Fin 2) : Pair H →L[ℂ] Pair H := matrixUnit i j

def right (i j : Fin 2) : Pair H →L[ℂ] Pair H := diag (Fin 2) (matrixUnit i j)

theorem left_mem (i j : Fin 2) : left i j ∈ algebra 2 M :=
  le_join_right _ _ (matrixUnit_mem i j)

theorem right_mem (i j : Fin 2) : right i j ∈ (algebra 2 M).commutant :=
  (ampli_apart (Fin 2) (apart_ancilla (Fin 2) M)).symm (diag_mem _ (matrixUnit_mem i j))

end UniqueCFT.Entropy.Pressure.Orbit
end

