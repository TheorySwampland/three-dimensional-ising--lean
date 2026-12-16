module

public import UniqueCFT.Lattice.Report.Arc.Cylinder
public import UniqueCFT.Lattice.Report.Arc.Erase
public import UniqueCFT.Lattice.Report.Arc.Score

/-! The derivative of one observed coarse letter. Its fine score
depends on precisely that panel. Choosing the observed letter after
conditional expectation gives the one-letter insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} [FiniteDimensional ℝ B]

open Posterior (observed)

def selector (B Y : Type) [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [Fintype Y] (i : Site) (y : Y) : Local B Y :=
  cylinder (S := {i}) (f := fun x => if x i = y then (1:B) else 0)
    (fun _ _ h => by rw [h i (Finset.mem_singleton_self _)])

theorem eval_selector (i : Site) (y : Y) (x : Site → Y) :
    eval x (selector B Y i y) = if x i = y then 1 else 0 := by rw [selector,eval_cylinder]

namespace Differential

variable (D : Differential A B) (c : Base B) (T : Reading b n Y)
    (R : Module.End B (Local B Y))

def fineScore (i : Site) (y : Y) : Local B Y :=
  cylinder (S := Seam.cell n i)
    (f := fun x => D.logScore c T (observed i x) y)
    (fun _ _ h => congrArg (fun z => D.logScore c T z y)
      (funext fun j => h _ (Formula.offset n i j).property))

theorem eval_fineScore (i : Site) (y : Y) (x : Site → Y) :
    eval x (D.fineScore c T i y) = D.logScore c T (observed i x) y := by
  rw [fineScore,eval_cylinder]

def insertion (i : Site) (J : Local B Y) : Local B Y :=
  ∑ y, prod B Y (selector B Y i y) (R (prod B Y J (D.fineScore c T i y)))

theorem eval_insertion (i : Site) (J : Local B Y) (x : Site → Y) :
    eval x (D.insertion c T R i J) =
      eval x (R (prod B Y J (D.fineScore c T i (x i)))) := by
  simp only [insertion,map_sum,eval_prod,eval_selector,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq (Finset.univ : Finset Y) (x i),ite_eq_left (Finset.mem_univ _)]

theorem fineScore_shift (i : Site) (y : Y) :
    shiftA B Y (n • i) (D.fineScore c T 0 y) = D.fineScore c T i y := by
  apply eval_ext
  intro x
  rw [shiftA_eval,eval_fineScore,eval_fineScore]
  refine congrArg (fun z => D.logScore c T z y) (funext fun j => ?_)
  change x (n • i + (j.val + n • (0:Site))) = x (j.val + n • i)
  rw [smul_zero,add_zero,add_comm]

theorem insertion_shift
    (hR : ∀ (i : Site) (J : Local B Y), shiftA B Y i (R J) = R (shiftA B Y (n • i) J))
    (i : Site) :
    shiftA B Y i (D.insertion c T R 0 (unit B Y)) = D.insertion c T R i (unit B Y) := by
  apply eval_ext
  intro x
  rw [shiftA_eval,eval_insertion,eval_insertion,←shiftA_eval,hR,shift_prod,shift_unit,
    fineScore_shift,Projection.shift,add_zero]

end Differential

end UniqueCFT.Report.Arc
end
