module

public import UniqueCFT.Lattice.Report.Arc.EraseScore
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Centered row insertions in an arbitrary tangent direction,
including those which do not arise from the parameter of the arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {B : Type} [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n k : ℕ} {c : Base B}

open Posterior (observed odds wordOdds ratio eval_ratio Solved WordLaw reverse)
open Instrument (overwrite overwrite_val)
open Resampling (Word)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

variable (g : Response.Block.Table n Y → Y → B)

section

variable [FiniteDimensional ℝ B] (R : Module.End B (Local B Y))

def scoreCylinder (i : Site) (y : Y) : Local B Y :=
  cylinder (S := Seam.cell n i)
    (f := fun x => g (observed i x) y)
    (fun _ _ h => congrArg (fun z => g z y)
      (funext fun j => h _ (Formula.offset n i j).property))

theorem eval_scoreCylinder (i : Site) (y : Y) (x : Site → Y) :
    eval x (scoreCylinder g i y) = g (observed i x) y := by
  rw [scoreCylinder,eval_cylinder]

def scoreInsertion (i : Site) (J : Local B Y) : Local B Y :=
  ∑ y, prod B Y (selector B Y i y) (R (prod B Y J (scoreCylinder g i y)))

theorem eval_scoreInsertion (i : Site) (J : Local B Y) (x : Site → Y) :
    eval x (scoreInsertion g R i J) =
      eval x (R (prod B Y J (scoreCylinder g i (x i)))) := by
  simp only [scoreInsertion,map_sum,eval_prod,eval_selector,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq (Finset.univ : Finset Y) (x i),ite_eq_left (Finset.mem_univ _)]

theorem scoreCylinder_shift (i : Site) (y : Y) :
    shiftA B Y (n • i) (scoreCylinder g 0 y) = scoreCylinder g i y := by
  apply eval_ext
  intro x
  rw [shiftA_eval,eval_scoreCylinder,eval_scoreCylinder]
  refine congrArg (fun z => g z y) (funext fun j => ?_)
  change x (n • i + (j.val + n • (0:Site))) = x (j.val + n • i)
  rw [smul_zero,add_zero,add_comm]

theorem scoreInsertion_shift
    (hR : ∀ (i : Site) (J : Local B Y), shiftA B Y i (R J) = R (shiftA B Y (n • i) J))
    (i : Site) :
    shiftA B Y i (scoreInsertion g R 0 (unit B Y)) = scoreInsertion g R i (unit B Y) := by
  apply eval_ext
  intro x
  rw [shiftA_eval,eval_scoreInsertion,eval_scoreInsertion,←shiftA_eval,hR,shift_prod,shift_unit,
    scoreCylinder_shift,Projection.shift,add_zero]

end

variable {T : Reading c n Y} {g : Response.Block.Table n Y → Y → B}
    (hg : ∀ z, ∑ y, T.value z y * g z y = 0)

include hg in
theorem word_scoreCylinder {i : Site} (hi : i ∈ box k) (x y : Site → Y) :
    ∑ v : Word Y k, g (observed i y) (overwrite (box k) x v i) *
      wordOdds T k x v y = 0 := by
  let t : ↥(box k) := ⟨i,hi⟩
  let U := T
  let F := fun (j : ↥(box k)) (z : Y) =>
    (if j = t then g (observed i y) z else 1) * odds U j.val (x j.val) z y
  have he (v : Word Y k) :
      g (observed i y) (overwrite (box k) x v i) * wordOdds U k x v y =
        ∏ j : ↥(box k), F j (v j) := by
    unfold F
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq' _ t,ite_eq_left (Finset.mem_univ _),
      wordOdds,←Finset.prod_coe_sort]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
    · rw [overwrite,dite_eq_left hi]
    rw [overwrite_val]
  refine (Finset.sum_congr rfl fun v _ => he v).trans ?_
  rw [←Fintype.prod_sum F]
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  simp only [F,ite_true,odds]
  have hz := hg (observed i y)
  refine Eq.trans ?_ ((congrArg (· * Posterior.inverse c (U.value (observed i y) (x i))) hz).trans
    (zero_mul _))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by change _ = U.value _ _ * _ * _; rw [mul_comm _ (g ..),mul_assoc]

variable [FiniteDimensional ℝ B]

include hg in
theorem word_scoreInsertion {i : Site} (hi : i ∈ box k) (x : Site → Y) (J : Local B Y) :
    ∑ v : Word Y k, prod B Y (prod B Y J (scoreCylinder g i (overwrite (box k) x v i)))
      (ratio T k x v) = 0 := by
  apply eval_ext
  intro y
  simp only [map_sum,eval_prod,eval_scoreCylinder,eval_ratio,map_zero,mul_assoc,←Finset.mul_sum]
  rw [word_scoreCylinder hg hi,mul_zero]

variable {w : Weight} {a : Y} {q u : B ⊗[ℝ] Space Y} {i : Site}
    (h : Solved w a q T) (hw : WordLaw w a q u T)

include h hw

theorem project_scoreInsertion (hg : ∀ z, ∑ y, T.value z y * g z y = 0) (hi : i ∈ box k) (J : Local B Y) :
    Resampling.project c w a u k
      (scoreInsertion g (reverse w a q T) i J) = 0 := by
  let U := T
  let R := reverse w a q U
  apply eval_ext
  intro x
  have hs := congrArg (fun F => eval x (R F)) (word_scoreInsertion hg hi x J)
  simp only [map_sum,map_zero] at hs
  rw [Resampling.project_apply,map_zero]
  simp only [eval_scoreInsertion,hw.change h,←Finset.mul_sum]
  exact (congrArg (Resampling.mass c w a u k x ((box k).restrict x) * ·) hs).trans (mul_zero _)

theorem read_scoreInsertion (hg : ∀ z, ∑ y, T.value z y * g z y = 0) {Z : Type} [AddCommGroup Z] [Module B Z]
    (L : Local B Y →ₗ[B] Z) (hl : ∀ m F, L (Resampling.project c w a u m F) = L F)
    (i : Site) (J : Local B Y) :
    L (scoreInsertion g (reverse w a q T) i J) = 0 := by
  rw [←hl (latticeRadius i),project_scoreInsertion h hw hg
    (mem_box_iff_latticeRadius_le.mpr le_rfl),map_zero]


end UniqueCFT.Report.Arc
end
