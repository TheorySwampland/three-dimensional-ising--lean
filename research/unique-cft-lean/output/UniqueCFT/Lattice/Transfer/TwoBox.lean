module

public import UniqueCFT.Lattice.Transfer.FreeShell

/-!
# Approximating the paired shell form by arbitrary plane predictions
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open Entropy Entropy.Transfer Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ} {U M : Finset PlaneSite} {Z : Finset ↥(box n)}

def readTwo (f : Pattern U → Pattern M → ℝ) (σ : BoxConfig n) :=
  f (readPlane n U σ) (readPlane n M σ)

def boxError (F f : BoxConfig n → ℝ) : ℝ :=
  Real.sqrt (DSS.average (boxJ n) 0 (fun σ => (F σ - f σ) * (F (reverse n σ) - f σ)))

theorem Layout.insertion_error (L : Layout n ∅ U ∅ M) (hZ : Z ⊆ upper n)
    (B : Matrix (Pattern U) (Pattern U) ℝ) {F G : BoxConfig n → ℝ}
    (lf : SpinLocal Z F) (lg : SpinLocal Z G)
    (hg : ∀ σ, |G σ| ≤ 1) (f g : Pattern U → Pattern M → ℝ)
    (hf : ∀ u m, |f u m| ≤ 1) :
    |DSS.average (boxJ n) 0 (fun σ => F σ * L.proxy noPattern B Z σ * G (reverse n σ)) -
      DSS.average (boxJ n) 0 (fun σ => readTwo f σ *
        Transfer.insertAt (planeBoxLaw n) M (B * Matrix.diagonal (fun i => g i (readPlane n M σ)))
          (planeBoxRead σ))| ≤
        ‖B‖ * (boxError F (readTwo f) + boxError G (readTwo g)) := by
  let fu (z : Pattern Z) := F (extendSpin Z z)
  let gu (z : Pattern Z) := G (extendSpin Z z)
  have hF (σ : BoxConfig n) : fu (readPattern Z σ) = F σ := lf.factor σ
  have hG (σ : BoxConfig n) : gu (readPattern Z σ) = G σ := lg.factor σ
  have h := matrixPair_error B (L.planeNorm hZ hf)
    (L.shellNorm hZ (F := fun _ _ => gu) (fun _ _ _ => hg _))
    (x := shellVector (L.freeWave Z) (fun _ _ => fu)) (y' := planeVector L.freeMass g)
  rw [L.insertion_shell hZ, L.insertion_plane, L.residual_square hZ,
    L.residual_square hZ] at h
  simp only [hF, hG] at h
  exact h

end UniqueCFT.Record
end
