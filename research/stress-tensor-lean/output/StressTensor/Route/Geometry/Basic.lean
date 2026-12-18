module

public import StressTensor.Route.Basic
public import NonzeroQFT.GriffithsBox

/-! Keep all original positively oriented bonds as edge labels. A folded
edge of orbit size m is therefore counted m times, with its original
coupling on each copy. Only the endpoints move into the chamber. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (boxBonds boxBondTarget)

/-- Folded endpoints on the original edge set, including the free Gibbs
identity, a degree bound, and the retained representative of every
chamber bond. -/
structure Edges (f : Fold) (R : ℕ) where
  u : Site × Fin 3 → Site
  v : Site × Fin 3 → Site
  left : ∀ e ∈ boxBonds R, Valid f R (u e)
  right : ∀ e ∈ boxBonds R, Valid f R (v e)
  adjacent : ∀ {x : Site} (d : Fin 3), Valid f R x → Valid f R (x + Pi.single d 1) →
    (x, d) ∈ boxBonds R ∧ u (x, d) = x ∧ v (x, d) = x + Pi.single d 1
  degree : ∀ x : Site, ((boxBonds R).filter (fun e => u e = x ∨ v e = x)).card ≤ 24
  weight_eq : ∀ (β : ℝ) (σ : BoxConfig R), weight β .free σ =
    Real.exp (∑ e ∈ boxBonds R, ∑ c : Color, β * (Y f R (u e) c σ * Y f R (v e) c σ))

end StressTensor.Route
end
