module

public import UniqueCFT.Entropy.Purification.Row
public import UniqueCFT.Entropy.WordVector

/-! Two variational problems on a Hilbert space and its finite
amplification. The second family consists of rectangular intertwiners.
No cyclicity or faithfulness assumption enters either problem. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι]

namespace Purification

/-- A row of operators in the commutant, regarded as a single operator. -/
def intertwiners (ι : Type*) [Fintype ι] (M : VonNeumannAlgebra H) :
    Submodule ℂ (Space ι H →L[ℂ] H) where
  carrier := {B | ∀ X ∈ M, ∀ u, B (diag ι X u) = X (B u)}
  zero_mem' := by intro X _ u; simp
  add_mem' := by
    intro B C hB hC X hx u
    rw [add_apply, hB X hx, hC X hx, add_apply, map_add]
  smul_mem' := by
    intro a B hB X hx u
    rw [smul_apply, hB X hx, smul_apply, map_smul]

/-- Optimization over the original algebra with an amplified reference. -/
def directScore (M : VonNeumannAlgebra H) (ξ : H) (η : Space ι H) (δ : H) (t p : ℝ) : ℝ :=
  ⨆ X : ↥M, 2 * (inner ℂ δ (X.val ξ)).re -
    (t * ‖X.val ξ‖ ^ 2 + p * ‖diag ι (star X.val) η‖ ^ 2)

/-- Optimization over rectangular rows in the commutant. -/
def dualScore (M : VonNeumannAlgebra H) (ξ : H) (η : Space ι H) (δ : H) (t p : ℝ) : ℝ :=
  ⨆ B : ↥(intertwiners ι M), 2 * (inner ℂ δ (B.val η)).re -
    (t * ‖B.val η‖ ^ 2 + p * ‖B.val.adjoint ξ‖ ^ 2)

end Purification

namespace Chart

variable {F : VonNeumannAlgebra H} {n : ℕ} (e : Chart F n)

/-- The column of vacuum vectors belonging to the selected row. -/
def rowVector (Ω : H) (i : Fin n) : Space (Fin n) H :=
  WithLp.toLp 2 (fun j => e.unit i j Ω)

theorem rowVector_apply (Ω : H) (i j : Fin n) : e.rowVector Ω i j = e.unit i j Ω := rfl

theorem rowResolvent_direct (Ω : H) (P : VonNeumannAlgebra H) (i : Fin n) (t : ℝ) :
    e.rowResolvent Ω P i t = Purification.directScore (join F P) Ω (e.rowVector Ω i)
      (e.unit i i Ω) t (e.spectrum.weights Ω i) := by
  unfold rowResolvent Purification.directScore rowObjective
  apply iSup_congr
  intro X
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

end Chart
end UniqueCFT.Entropy.PulseWord.Algebra
end
