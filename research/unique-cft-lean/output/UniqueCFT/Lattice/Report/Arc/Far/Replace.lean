module

public import UniqueCFT.Lattice.Report.Arc.Far.Bounds
public import UniqueCFT.Lattice.Report.Arc.Divergence
public import UniqueCFT.Lattice.Report.Null.Resampling.Invariant

/-! A marked reading annihilates the discrepancy of a finite conditional
expectation at any translated center. Exterior factors are unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Radial Resampling Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {L : Local B Y →ₗ[B] Mark B H}

theorem project_outer (b : Null.Base B) (w : Weight) (a : Y) (q : B ⊗[ℝ] Space Y)
    {k : ℕ} {y : Site} {J : Local B Y} (hj : Separation.Outside y k J) (V : Local B Y) :
    project b w a q k (prod B Y (shiftA B Y (-y) J) V) =
      prod B Y (shiftA B Y (-y) J) (project b w a q k V) := by
  apply eval_ext
  intro x
  rw [project_apply,eval_prod,project_apply,Finset.mul_sum,shiftA_eval]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [eval_prod,shiftA_eval,hj (Instrument.overwrite (box k) x z) x (fun i hi => by simp [Instrument.overwrite,hi]),mul_left_comm]

theorem replace_shift (hq : RegularEnergy w a q)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (k : ℕ) (y : Site) (V : Local B Y) :
    L (shiftA B Y y V) = L (shiftA B Y y (project b w a q k V)) := by
  have h : V - project b w a q k V ∈ extended b w a q := by
    apply finite_early (m := k)
    intro j hj
    rw [map_sub,project_nested b w a q hq.compatible k j hj,sub_self]
  simpa only [map_sub,sub_eq_zero] using hz _ (extended_shift b w a q hq y _ h)

theorem replace_outer (hq : RegularEnergy w a q)
    (hz : ∀ F ∈ extended b w a q, L F = 0)
    {k : ℕ} {y : Site} {J : Local B Y} (hj : Separation.Outside y k J) (V : Local B Y) :
    L (prod B Y J (shiftA B Y y V)) =
      L (prod B Y J (shiftA B Y y (project b w a q k V))) := by
  have hs := replace_shift hq hz k y (prod B Y (shiftA B Y (-y) J) V)
  rw [project_outer b w a q hj] at hs
  simpa only [shift_prod,shift_shift,add_neg_cancel,Arc.shift_zero] using hs

theorem replace_truncate (hq : RegularEnergy w a q)
    (hz : ∀ F ∈ extended b w a q, L F = 0)
    {k : ℕ} {x y : Site} (hxy : k+k < latticeRadius (x-y)) (J V : Local B Y) :
    L (prod B Y (shiftA B Y x (truncate a k J)) (shiftA B Y y V)) =
      L (prod B Y (shiftA B Y x (truncate a k J)) (shiftA B Y y (project b w a q k V))) :=
  replace_outer hq hz ((truncate_reads a k J).outside x y hxy) V

end UniqueCFT.Report.Arc.Far
end
