module

public import UniqueCFT.Lattice.Report.Lift.Derivative
public import UniqueCFT.Lattice.Report.Lift.Width
public import UniqueCFT.Lattice.Report.Projection.Shift

/-! Moving the continuum sample through a coarse lattice offset
moves its fine reading by precisely n times that offset. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Response.Block
open scoped Classical

theorem fine_shift (n : ℕ) (hn : 0 < n) (Δ : ℝ) (j : Site) (X : TemperedField) :
    fine n hn Δ (Coupling.shift (latticePoint 1 j) X) =
      Coupling.shift (latticePoint 1 (n • j)) (fine n hn Δ X) := by
  have he : latticePoint 1 (n • j) = (n:ℝ) • latticePoint 1 j := by
    ext k
    simp only [latticePoint,Pi.smul_apply,nsmul_eq_mul n (j k),Int.cast_mul,
      Int.cast_natCast,one_mul,smul_eq_mul]
  ext f
  rw [Coupling.shift_apply,fine,fine,smul_apply,
    smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Coupling.shift_apply]
  apply congrArg (fun c : ℝ => (n:ℝ)^(3-Δ) • c)
  apply congrArg X
  apply SchwartzMap.ext
  intro y
  change f ((n:ℝ) • (y-latticePoint 1 j)) = f ((n:ℝ) • y-latticePoint 1 (n • j))
  rw [smul_sub,he]

theorem fine_offset (n : ℕ) (hn : 0 < n) (Δ : ℝ) (j : Site) (k : Index n)
    (X : TemperedField) :
    Coupling.shift (latticePoint 1 (Formula.offset n j k).val) (fine n hn Δ X) =
      fineShift n hn Δ k (Coupling.shift (latticePoint 1 j) X) := by
  rw [fineShift,fine_shift,←Projection.shift_sum]
  exact congrArg (fun i => Coupling.shift (latticePoint 1 i) (fine n hn Δ X))
    (add_comm k.val (n • j))

end UniqueCFT.Report.Lift
end
