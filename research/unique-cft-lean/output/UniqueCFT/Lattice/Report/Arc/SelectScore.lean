module

public import UniqueCFT.Lattice.Report.Arc.LimitResponse
public import UniqueCFT.Lattice.Report.Arc.Separation.Pair
public import UniqueCFT.Lattice.Report.Arc.Separation.Summable

/-! Multiplying by the selected coarse letter costs only a fixed
power of the displacement in each seminorm. The connected insertion
therefore remains summable in all the localization seminorms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} [FiniteDimensional ℝ B]

namespace Posterior

open Separation

variable (D : Differential A B) (c : Base B) (T : Reading b n Y)
    (R : Module.End B (Local B Y))

def selected (J : Local B Y) (i : Site) : Local B Y :=
  D.insertion c T R i J -
    prod B Y (R J) (D.insertion c T R i (unit B Y))

theorem selected_eval (J : Local B Y) (i : Site) (x : Site → Y) :
    eval x (selected D c T R J i) =
      eval x (limitPair R J (D.fineScore c T i (x i))) := by
  have he (V : Local B Y) : prod B Y (unit B Y) V = V :=
    eval_ext fun y => by rw [eval_prod,eval_unit,one_mul]
  rw [selected,map_sub,eval_prod,D.eval_insertion,D.eval_insertion,he,limitPair,map_sub,eval_prod]

theorem selected_sum (J : Local B Y) (i : Site) :
    selected D c T R J i =
      ∑ y, prod B Y (selector B Y i y) (limitPair R J (D.fineScore c T i y)) := by
  apply eval_ext
  intro x
  rw [selected_eval,map_sum]
  simp only [eval_prod,eval_selector,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq (Finset.univ : Finset Y) (x i),ite_eq_left (Finset.mem_univ _)]

theorem selector_rows (y : Y) :
    spatial.coarse.Rows (fun i => selector B Y i y) := by
  have hs := (Scale.const_rows spatial (selector B Y 0 y)).shift id
    (fun p => spatial.power p)
  refine hs.congr fun i => eval_ext fun x => ?_
  rw [shiftA_eval,eval_selector,eval_selector,Projection.shift,add_zero,id_eq]

variable {c D T} {w : Weight} {a : Y} {q : B ⊗[ℝ] Space Y}

theorem selected_rows (h : Solved w a q (T.project c D.project))
    (hc : Resampling.RegularEnergy w a q) (ho : Odd n) (J : Local B Y) :
    spatial.Rows (selected D c T (reverse w a q (T.project c D.project)) J) := by
  let R := reverse w a q (T.project c D.project)
  have hf (y : Y) : spatial.Rows (fun i =>
      prod B Y (selector B Y i y) (limitPair R J (D.fineScore c T i y))) := by
    have ht := pair_at h hc ho spatial_near spatial_short (v := fun z => n • z)
      (spatial_short.scale n) (fun z => by rw [Seam.radius_mul]; exact Nat.le_mul_of_pos_left _ ho.pos)
      J (D.fineScore c T 0 y)
    simp only [D.fineScore_shift] at ht
    exact ht.left (selector_rows y)
  exact (Scale.sum_rows Finset.univ hf).congr fun i => (selected_sum D c T R J i).symm

end Posterior

end UniqueCFT.Report.Arc
end
