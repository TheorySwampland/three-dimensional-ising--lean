module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPlane
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBase
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPair
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLift
import Mathlib.Tactic.Positivity

/-! The number of samples grows by at most N ↦ 2 N² per dimension.
The cost bound depends on the ambient space alone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

universe u

def Cutting : Prop :=
  ∀ {E Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (P : E →ₗ[ℝ] Y) (L : E →ₗ[ℝ] ℝ), (∀ x, ‖x‖ ≤ ‖P x‖ + |L x|) →
      ∀ N, ∃ D ≥ (0:ℝ), Cut P L N D

theorem compress_of_cutting (hs : Cutting.{u}) (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Sparse E := by
  induction e : Module.finrank ℝ E using Nat.strong_induction_on generalizing E with
  | ind m ih =>
    rcases subsingleton_or_nontrivial E with h|h
    · exact sparse_subsingleton E
    obtain ⟨Y,P,L,hy,hP,hL,hPL⟩ := plane E
    obtain ⟨N,C,hC,hdown⟩ := ih _ (hy.trans_eq e) Y rfl
    obtain ⟨D,hD,hcut⟩ := hs P L hPL N
    have hp : Pair P L := by
      intro ι _ d n z v hd hz hv hn
      exact pair (fun k _ => hd k) hz P L hPL hv hn
    refine ⟨N*(2*N),(3*(D*C)+2) + C*(3*(D*C)+3),by positivity,?_⟩
    exact bound_lift (P := P) (L := L) (N := N) (C := C) (D := D) hdown hcut hp
      hC hD hP hL hPL

end UniqueCFT.Rigidity.Velocity.Circuit
end
