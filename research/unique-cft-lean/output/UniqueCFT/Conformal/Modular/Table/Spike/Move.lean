module

public import UniqueCFT.Conformal.Modular.Table.Spike.Cluster

/-! The horizontal action intertwines the flows of translated profiles.
This follows algebraically from the uniqueness of the half-sided path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Spike

open Geometry.Wedge Entropy.Pressure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {f : Profile}

theorem transport {D : Geometry.Wedge.Modular H} {M A : VonNeumannAlgebra H}
    {U : Flow (Motion H)} (h : Path D M A U) {W : Motion H} (hw : W D.vacuum = D.vacuum) :
    Path D (conjugate W M) (conjugate W A) (Flow.conj W U) where
  fix t := by
    have h' : (W⁻¹ : Motion H) D.vacuum = D.vacuum :=
      (congrArg W.symm hw).symm.trans (W.symm_apply_apply _)
    simp only [Flow.conj, LinearIsometryEquiv.coe_mul, Function.comp_apply, h', h.fix, hw]
  move := by
    change conjugate (W * U 1 * W⁻¹) _ = _
    rw [conjugate_mul, conjugate_inv, conjugate_mul, h.move]
  scale r hr t := by
    rw [D.covariant M W hw _ hr]
    change _ * (W * U t * W⁻¹) = (W * U (r*t) * W⁻¹) * _
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (D.boost M r), h.scale _ hr, mul_assoc]

theorem move_flow (S : System H) (hf : Direction f) (a : ℝ) :
    S.flow (translate a f) = Flow.conj (S.weyl.op (-a) 0) (S.flow f) := by
  have he := transport (S.path hf.allowed) (S.vacuum_weyl (-a) 0)
  rw [S.horizontal, horizontal_cut] at he
  exact (S.path (hf.translate a).allowed).unique he

theorem dist_move (S : System H) (hf : Direction f) (a t : ℝ) (x : H) :
    dist (S.flow (translate a f) t (S.weyl.op (-a) 0 x)) (S.weyl.op (-a) 0 x) =
      dist (S.flow f t x) x := by
  rw [move_flow S hf]
  let W := S.weyl.op (-a) 0
  change dist (W (S.flow f t (W.symm (W x)))) (W x) = _
  rw [W.symm_apply_apply, W.isometry.dist_eq]

end UniqueCFT.Modular.Table.Spike
end
