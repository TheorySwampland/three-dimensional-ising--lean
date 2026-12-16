module

public import UniqueCFT.Lattice.Report.Arc.CellLaw
public import UniqueCFT.Lattice.Report.Arc.ShiftRule
public import UniqueCFT.Lattice.Report.Null.Resampling.ShiftBalance
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A single change at the centered cell fixes every output word
ratio. Translation of the posterior supplies the displaced test and
compatibility of the energy supplies the matching finite-box ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Instrument Radial
open Null.Resampling (Word)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q u : A ⊗[ℝ] Space Y} {T : Reading B n Y}

def CenterLaw (w : Weight) (a : Y) (q u : A ⊗[ℝ] Space Y) (T : Reading B n Y) : Prop :=
  ∀ (x : Site → Y) (c : Y),
    Resampling.mass B w a u 0 x (fun _ => c) =
      Resampling.mass B w a u 0 x (fun _ => x 0) *
        eval x (reverse w a q T (single T 0 (x 0) c))

theorem single_shift (T : Reading B n Y) (i : Site) (b c : Y) :
    shiftA A Y (n • i) (single T 0 b c) = single T i b c := by
  refine eval_ext fun x => ?_
  rw [shiftA_eval,eval_single,eval_single,odds,odds]
  have he : observed (n := n) 0 (Projection.shift (n • i) x) = observed i x := by
    funext d
    change x (n • i + (d.val+n • (0:Site))) = x (d.val+n • i)
    rw [smul_zero,add_zero,add_comm]
  rw [he]

omit [Fintype Y] in
private theorem zero_site (d : ↥(box 0)) : d.val = 0 :=
  latticeRadius_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_box_iff_latticeRadius_le.mp d.property))

omit [Fintype Y] in
private theorem insert_single {m : ℕ} (i : ↥(box m)) (v : Word Y m) (c : Y) :
    Resampling.insertAt i.val v (fun _ : ↥(box 0) => c) = Function.update v i c := by
  funext b
  by_cases hb : b = i
  · subst b
    have hh : (0:Site) ∈ box 0 := mem_box_iff_latticeRadius_le.mpr (latticeRadius_eq_zero.mpr rfl).le
    simp [Resampling.insertAt,hh]
  have hh : b.val - i.val ∉ box 0 := by
    intro h
    exact hb (Subtype.ext (sub_eq_zero.mp (zero_site ⟨_,h⟩)))
  rw [Resampling.insertAt,dite_eq_right hh,Function.update_of_ne hb]

set_option maxHeartbeats 500000 in
theorem CenterLaw.cell (hu : CenterLaw w a q u T)
    (hs : Solved w a q T) (hq : Resampling.RegularEnergy w a q)
    (hv : Resampling.RegularEnergy w a u) (ho : Odd n) :
    CellLaw w a q u T := by
  intro m x v i c
  let y := Projection.shift i.val (overwrite (box m) x v)
  have h₀ : y 0 = v i := by simp [y,Projection.shift]
  have hi : latticeRadius i.val + 0 ≤ m := by
    rw [Nat.add_zero]
    exact mem_box_iff_latticeRadius_le.mp i.property
  have hp : Resampling.portion i.val hi v = fun _ => y 0 := by
    funext d
    rw [h₀,Resampling.portion,Function.comp_apply]
    exact congrArg v (Subtype.ext (show i.val+d.val = i.val by rw [zero_site,add_zero]))
  have hx : Resampling.mass B w a u m x (Function.update v i c) *
      Resampling.mass B w a u 0 y (fun _ => y 0) =
      Resampling.mass B w a u m x v * Resampling.mass B w a u 0 y (fun _ => c) := by
    apply Resampling.mass_cross_of_add
    have hh := hv.shift_difference i.val hi x v (fun _ : ↥(box 0) => c)
    dsimp only at hh
    rw [insert_single,hp] at hh
    exact (sub_eq_sub_iff_add_eq_add.mp hh).trans (add_comm _ _)
  have hr : eval y (reverse w a q T (single T 0 (y 0) c)) =
      eval (overwrite (box m) x v) (reverse w a q T (single T i.val (v i) c)) := by
    rw [h₀,←single_shift T i,←hs.shift hq ho,shiftA_eval]
  rw [hu y c,hr,←mul_assoc,mul_right_comm (Resampling.mass B w a u m x v)] at hx
  have ht := inverse_mul B (show 0 < B.residue (Resampling.mass B w a u 0 y (fun _ => y 0))
    by rw [Resampling.residue_mass]; exact Resampling.p_pos _ _ _ _ _ _ _)
  have hv : IsUnit (Resampling.mass B w a u 0 y (fun _ => y 0)) :=
    ⟨⟨_,_,(mul_comm _ _).trans ht,ht⟩,rfl⟩
  exact hv.mul_left_inj.mp hx

end UniqueCFT.Report.Arc.Posterior
end
