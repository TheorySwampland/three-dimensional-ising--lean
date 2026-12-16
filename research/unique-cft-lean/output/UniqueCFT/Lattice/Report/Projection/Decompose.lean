module

public import UniqueCFT.Lattice.Report.Projection.Prefix
public import UniqueCFT.Lattice.Report.Projection.Summation
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The source read from a specification is the sum of the same
successive changes as the initial observable, translated separately.
Both series have summable bounds in the input modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D
open Radial (ordinal Weight past source density)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} {r C : ℝ} {f : (Site → A) → ℝ} {w : Weight}

private theorem translated_past (a b : A) (x : Site → A) (j : Site) :
    shift (-j) (Function.update (past a x) 0 b) =
      Function.update (earlier a j (shift (-j) x)) j b := by
  funext k
  rw [shift]
  by_cases he : k = j
  · rw [he,neg_add_cancel,Function.update_self,Function.update_self]
  have hh : -j+k ≠ 0 := fun h => he (neg_add_eq_zero.mp h).symm
  have ht := Radial.ordinal_add j (-j+k)
  rw [show -j+k+j = k by abel] at ht
  rw [Function.update_of_ne hh,Function.update_of_ne he,past,earlier]
  by_cases hk : ordinal k < ordinal j
  · rw [ite_eq_left (ht.mp hk),ite_eq_left hk]; rfl
  rw [ite_eq_right (mt ht.mpr hk),ite_eq_right hk]

theorem source_change (a : A) (f : (Site → A) → ℝ) (x : Site → A) (j : Site) :
    change a f (-j) (Function.update (past a x) 0 (x 0)) = orderedChange a f j (shift (-j) x) := by
  have ha : a = earlier a j (shift (-j) x) j := (ite_eq_right (lt_irrefl _)).symm
  have hx : shift (-j) x j = x 0 := by rw [shift,neg_add_cancel]
  rw [change,Function.update_idem,translated_past,translated_past,orderedChange,hx]
  exact congrArg (fun t => f (Function.update (earlier a j (shift (-j) x)) j (x 0)) - f t)
    (by conv => lhs; arg 3; rw [ha]
        exact Function.update_eq_self _ _)

namespace Decay

variable (hf : Decay r C f)
include hf

theorem orderedChange_box (hw : w.value^2*r < 1) (a : A) (j : Site) :
    BoxBound w (4*C*(w.value*r)^latticeRadius j) (orderedChange a f j) := by
  have hp := w.pos
  have hc := hf.nonneg
  have hr := hf.pos
  have hB : 2*C ≤ 4*C := by linarith only [hc]
  have ht : w.value*r ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [w.lo] : w.value ≤ w.value^2) hr.le).trans hw.le
  have hs := one_le_pow₀ (n := latticeRadius j) w.lo.le
  refine ⟨by positivity,fun x => (hf.orderedChange_bound a j x).trans ?_,?_⟩
  · rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hB.trans (le_mul_of_one_le_right (by positivity) hs)) (by positivity)
  intro m x y hxy
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total m (latticeRadius j) with hl|hl
  · refine (mul_le_mul ((abs_sub _ _).trans (add_le_add
      (hf.orderedChange_bound a j x) (hf.orderedChange_bound a j y)))
      (pow_le_pow_right₀ w.lo.le hl) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  refine (mul_le_mul_of_nonneg_right (hf.orderedChange_vary a j x m y hxy)
    (by positivity : 0 ≤ w.value^m)).trans ?_
  have hu := mul_le_mul hB (pow_le_pow_of_le_one (by positivity) ht hl)
    (by positivity) (by positivity : 0 ≤ 4*C)
  refine le_trans ?_ hu
  rw [mul_pow,pow_succ]
  exact (le_of_eq (by ring : 2*C*(r^m*r)*w.value^m =
    2*C*(w.value^m*r^m)*r)).trans (mul_le_of_le_one_right (by positivity) hf.lt.le)

theorem moved_box (hw : w.value^2*r < 1) (a : A) (j : Site) :
    BoxBound w (8*C*(w.value^2*r)^latticeRadius j) (orderedChange a f j ∘ shift (-j)) := by
  have h := (hf.orderedChange_box hw a j).translated (-j)
  have he : latticeRadius (-j) = latticeRadius j := by
    simpa only [zero_sub,sub_zero] using IsingI.Harnack.radius_symm (0 : Site) j
  rw [he] at h
  convert h using 1
  rw [mul_pow,mul_pow,← pow_mul,two_mul,pow_add]
  ring

theorem source_pieces [Fintype A] (hw : w.value^2*r < 1) (a : A) (x : Site → A) :
    HasSum (fun j => (orderedChange a f j ∘ shift (-j)) x) (source w a (bracket w a f) 0 x) := by
  have he : Radial.shift 0 x = x := funext fun k => congrArg x (add_zero k)
  rw [source,he,density,sub_apply,hf.read_bracket hw,hf.read_bracket hw]
  have hz (i : Site) : change a f i (Function.update (past a x) 0 a) = 0 := by
    rw [change,Function.update_idem,sub_self]
  simp only [hz,tsum_zero,sub_zero]
  have hh := hf.change_summable a (Function.update (past a x) 0 (x 0))
  rw [← (Equiv.neg Site).tsum_eq]
  have ht := hh.comp_injective (Equiv.neg Site).injective
  convert ht.hasSum using 1
  funext j
  exact (source_change a f x j).symm
  rfl

end Decay
end UniqueCFT.Report.Projection
end
