module

public import UniqueCFT.Lattice.Report.Arc.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A scalar density with zero bracket is constant modulo the
three forward differences. The primitive is a convergent sum of
coordinate paths and remains exponentially localized. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Path

open QFTModel.Ising3D Projection Null
open Radial (Weight)
open scoped Classical

variable {Y : Type} {r C : ℝ} {f : (Site → Y) → ℝ} {w : Weight}

theorem rapid (hf : BoxBound w C f) : f ∈ localized Y := by
  refine localized_iff.mpr fun p => ?_
  let t := w.value⁻¹
  have hw := w.pos
  have ht : 0 < t := inv_pos.mpr hw
  have hC := hf.nonneg
  let g (n : ℕ) := (n:ℝ)^p * t^n
  have hs : Summable g := summable_pow_mul_geometric_of_norm_lt_one p
    (show ‖t‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos ht]; exact w.decay)
  refine ⟨max C (C*w.value*(∑' n, g n)),hC.trans (le_max_left _ _),
    fun x => (hf.size x).trans (le_max_left _ _),?_⟩
  intro m x y he
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left (hf.localize m x y he) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (hs.le_tsum (m+1) (fun n _ => by unfold g; positivity)) (by positivity))
  unfold g t
  rw [Nat.cast_add,Nat.cast_one,add_comm (m:ℝ),pow_succ w.value⁻¹]
  field_simp

def primitive (a : Y) (f : (Site → Y) → ℝ) (i : Fin 3) (x : Site → Y) :=
  ∑' j, term a f i j x

theorem primitive_gap [Fintype Y] (hf : Decay r C f) (hw : w.value^2*r < 1)
    (a : Y) (x : Site → Y) :
    f x - f (fun _ => a) - Radial.density w a x (bracket w a f) =
      ∑ i, (primitive a f i (shift (axis i) x) - primitive a f i x) := by
  have hs (i : Fin 3) : HasSum (fun j => term a f i j (shift (axis i) x) - term a f i j x)
      (primitive a f i (shift (axis i) x) - primitive a f i x) :=
    (term_summable hf hw a i _).hasSum.sub (term_summable hf hw a i _).hasSum
  have he := hf.source_pieces hw a x
  have hz : Radial.shift 0 x = x := funext fun k => congrArg x (add_zero k)
  rw [Radial.source,hz] at he
  have hu := (hf.orderedChanges a x).sub he
  refine hu.unique ?_
  have hh (j : Site) : orderedChange a f j x - (orderedChange a f j ∘ shift (-j)) x =
      ∑ i, (term a f i j (shift (axis i) x) - term a f i j x) :=
    (complete j (orderedChange a f j) x).symm
  simp only [hh,Fin.sum_univ_three]
  exact ((hs 0).add (hs 1)).add (hs 2)

theorem exists_primitive [Fintype Y] (F : ↥(localized Y)) (hf : Decay r C F.val)
    (hw : w.value^2*r < 1) (a : Y) (hb : bracket w a F.val = 0) :
    ∃ Z : Fin 3 → ↥(localized Y), F - F.val (fun _ => a) • one Y =
      ∑ i, (shiftMap Y (axis i) (Z i) - Z i) := by
  let Z (i : Fin 3) : ↥(localized Y) := ⟨primitive a F.val i,rapid (series_bound hf hw a i)⟩
  refine ⟨Z,Subtype.ext (funext fun x => ?_)⟩
  rw [Submodule.coe_sub,Submodule.coe_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show (one Y).val x = 1 from rfl,mul_one,Submodule.coe_sum,Finset.sum_apply]
  have hu := primitive_gap hf hw a x
  rw [hb,(Radial.density w a x).map_zero,sub_zero] at hu
  exact hu

end UniqueCFT.Report.Arc.Path
end
