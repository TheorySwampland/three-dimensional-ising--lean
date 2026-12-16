module

public import UniqueCFT.Entropy.Kosaki.FiberExterior
public import UniqueCFT.Entropy.MatrixRecovery

/-! Local matrices in the first coordinate of the single-copy
counting space. Exchanging the two coordinates identifies this
representation with the standard fiber action. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Single

open Entropy.Kosaki Entropy.Kosaki.Fiber ContinuousLinearMap

def representation (W U : Type*) [Fintype W] [Fintype U] [DecidableEq W] :
    MatrixRepresentation W (FiberSpace W U) where
  action := actExterior U
  add X Y := by
    apply ContinuousLinearMap.ext
    intro v
    apply (exchange W U).injective
    rw [add_apply, map_add, exchange_actExterior, exchange_actExterior, exchange_actExterior,
      act_add, add_apply]
  mul X Y := by
    apply ContinuousLinearMap.ext
    intro v
    apply (exchange W U).injective
    rw [comp_apply, exchange_actExterior, exchange_actExterior, exchange_actExterior,
      act_mul, comp_apply]
  smul c X := by
    apply ContinuousLinearMap.ext
    intro v
    apply (exchange W U).injective
    rw [smul_apply, map_smul, exchange_actExterior, exchange_actExterior, act_smul, smul_apply]
  transpose X := (actExterior_adjoint U X).symm
  bound := actExterior_norm_le U

end UniqueCFT.StripWindow.Single
end
