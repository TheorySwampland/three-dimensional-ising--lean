module

public import UniqueCFT.Lattice.Report.Arc.Wide
public import UniqueCFT.Lattice.Report.Arc.PosteriorRate
public import UniqueCFT.Lattice.Report.Arc.Separation.Trim
public import UniqueCFT.Lattice.Report.Seam.Cell
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Truncation estimates for a translated insertion. The truncation
radius can be chosen on either side of the division between the
points close to the origin and the points close to the outer edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical

variable {Y : Type} {n m j k : ℕ} {F : Row Y}

def length (k : ℕ) : ℝ := 1+(k:ℝ)

theorem length_pos (k : ℕ) : 0 < length k := by unfold length; positivity

theorem length_mono (h : k ≤ j) : length k ≤ length j :=
  add_le_add_right (Nat.cast_le.mpr h) _

theorem length_div {D : ℕ} (hD : 0 < D) (j : ℕ) :
    length j ≤ D * length (j/D) :=
  (Posterior.scale_div D j).resolve_right hD.ne'

theorem absorb {D C x : ℝ} {d : ℕ} (hx : 0 ≤ x)
    (h : length j ≤ D * length m)
    (hu : length m ^ (d+5) * x ≤ C * length j ^ d) :
    length j ^ 5 * x ≤ D^(d+5) * C := by
  have hp := length_pos j
  apply le_of_mul_le_mul_left _ (pow_pos hp d)
  rw [← mul_assoc,← pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h (d+5)) hx).trans ?_
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (hp.le.trans h) (length_pos m)
  rw [mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

variable (a : Y) (f : ↥(localized Y))

def clipped (m : ℕ) (u : Site) := shiftMap Y u (boxCut a m f)

theorem clipped_reads (m : ℕ) (u : Site) :
    Reads (box (latticeRadius u + m)) (clipped a f m u).val := by
  intro x y h
  apply boxCut_reads
  intro i hi
  refine h (u+i) (mem_box_iff_latticeRadius_le.mpr ?_)
  have hh := radius_triangle (u+i) u 0
  rw [add_sub_cancel_left,sub_zero,sub_zero] at hh
  have := mem_box_iff_latticeRadius_le.mp hi
  omega

theorem clipped_outside (u : Site) (hu : k + m < latticeRadius u) (x y : Site → Y)
    (h : ∀ i ∉ box k, x i = y i) :
    (clipped a f m u).val x = (clipped a f m u).val y := by
  apply boxCut_reads
  intro i hi
  apply h (u+i)
  intro he
  have hh := radius_triangle u (u+i) 0
  rw [show u-(u+i) = 0-i by abel,radius_symm 0 i,sub_zero,sub_zero,sub_zero] at hh
  have := mem_box_iff_latticeRadius_le.mp hi
  have := mem_box_iff_latticeRadius_le.mp he
  omega

theorem clipped_bound (m : ℕ) (u : Site) (x : Site → Y) :
    |(clipped a f m u).val x| ≤ Null.gauge 0 f + 1 :=
  (gauge_point 0 f _).trans (le_add_of_nonneg_right zero_le_one)

theorem clipped_error (m : ℕ) (u : Site) (p : ℕ) (x : Site → Y) :
    |(shiftMap Y u f).val x - (clipped a f m u).val x| ≤ (Null.gauge p f + 1) / length m ^ p := by
  rw [le_div_iff₀' (pow_pos (length_pos _) _)]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  exact gauge_gap p f (m := m) fun i hi => (cut_box a m (Projection.shift u x) hi).symm

theorem clip_cost (hg : Posterior.growth F) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j m : ℕ), length j ≤ D * length m →
      ∀ (u : Site) (x e : Site → Y),
      length j^5 * |F j x e (shiftMap Y u f).val - F j x e (clipped a f m u).val| ≤ K := by
  obtain ⟨d,C,hC,h⟩ := hg
  have hg' : 0 ≤ Null.gauge (d+5) f := apply_nonneg _ _
  refine ⟨D^(d+5) * ((Null.gauge (d+5) f + 1)*C),by positivity,?_⟩
  intro j m hj u x e
  rw [←map_sub]
  apply absorb (abs_nonneg _) hj
  have hm := length_pos m
  have hv := Posterior.scaled_jump (F := F j x e)
    (show 0 < (Null.gauge (d+5) f + 1) / length m ^ (d+5) by positivity)
    (h j x e) (g := (shiftMap Y u f).val - (clipped a f m u).val)
    (clipped_error a f m u (d+5))
  refine (mul_le_mul_of_nonneg_left hv (pow_pos hm _).le).trans_eq ?_
  rw [←mul_assoc,mul_div_cancel₀ _ (pow_pos hm _).ne',mul_assoc]
  rfl

end UniqueCFT.Report.Arc.Wide
end
