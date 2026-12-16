module

public import UniqueCFT.Analysis.Rigidity.Profile.Scale
public import UniqueCFT.Conformal.Radial.Ball
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The common mesh for two marked sites. Both coordinates are rounded
independently. At distinct limiting points their physical separation
converges to a positive number, so a growing intermediate ball fits
between the two unit representatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Rigidity.Profile (cell site site_cell_dist mesh_zero base_pos)
open scoped Topology

abbrev Label := Fin 2 × Fin 3

abbrev Points := Rigidity.Profile.Point Label

abbrev Grid := Rigidity.Profile.Grid Label

def point (x : Points) (i : Fin 2) : Point 2 := fun j => x (i,j)

def mark (z : Grid) (i : Fin 2) : Site := fun j => z (i,j)

def gap (x : Points) : ℝ := radius (point x 1 - point x 0)

def distance (z : Grid) : ℝ := radius (latticePoint 1 (mark z 1) - latticePoint 1 (mark z 0))

def width (z : Grid) : ℕ := ⌊distance z / 16⌋₊

variable {b : ℕ} {x : Points}

theorem gap_pos (hx : point x 1 ≠ point x 0) : 0 < gap x := by
  have hp := sqLength_pos (sub_ne_zero.mpr hx)
  rw [← radius_sq] at hp
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) fun he => (ne_of_gt hp)
    (by rw [show radius (point x 1 - point x 0) = 0 from he.symm]; norm_num)

theorem point_site (b n : ℕ) (z : Grid) (i : Fin 2) :
    point (site b n z) i = ((b:ℝ)^n)⁻¹ • latticePoint 1 (mark z i) := by
  funext j
  simp [point,site,latticePoint,mark,div_eq_inv_mul]

theorem gap_site (hb : 2 ≤ b) (n : ℕ) (z : Grid) :
    gap (site b n z) = ((b:ℝ)^n)⁻¹ * distance z := by
  rw [gap,point_site,point_site,← smul_sub,radius_scale (inv_pos.mpr (pow_pos (base_pos hb) _))]
  rfl

theorem continuous_gap : Continuous gap := by
  unfold gap point radius
  fun_prop

theorem gap_limit (hb : 2 ≤ b) (x : Points) :
    Tendsto (fun n => ((b:ℝ)^n)⁻¹ * distance (cell b n x)) atTop (𝓝 (gap x)) := by
  have hl : Tendsto (fun n => site b n (cell b n x)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => site_cell_dist hb n x) (mesh_zero hb))
  exact ((continuous_gap.tendsto x).comp hl).congr fun n => gap_site hb n _

theorem distance_limit (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) :
    Tendsto (fun n => distance (cell b n x)) atTop atTop := by
  have hp := gap_pos hx
  have ht := tendsto_pow_atTop_atTop_of_one_lt
    (by exact_mod_cast (by omega : 1 < b) : (1:ℝ) < b)
  refine (ht.atTop_mul_pos hp (gap_limit hb x)).congr fun n => ?_
  exact mul_inv_cancel_left₀ (pow_pos (base_pos hb) n).ne' _

theorem width_limit (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) :
    Tendsto (fun n => width (cell b n x)) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((distance_limit hb hx).atTop_div_const (by norm_num))

theorem width_far {z : Grid} (h : 10 ≤ width z) :
    8*(width z:ℝ) + 1 ≤ distance z := by
  have hp : 10 ≤ (width z:ℝ) := by exact_mod_cast h
  have hd : 0 ≤ distance z := Real.sqrt_nonneg _
  have hu : (width z:ℝ) ≤ distance z / 16 := Nat.floor_le (by positivity)
  linarith only [hp,hu]

theorem width_scale (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) :
    ∀ᶠ n : ℕ in atTop, (b:ℝ)^n ≤ (32 / gap x) * (1 + (width (cell b n x):ℝ)) := by
  have hp := gap_pos hx
  filter_upwards [(gap_limit hb x).eventually_const_le (half_lt_self hp)] with n hn
  have hn' := pow_pos (base_pos hb) n
  have hl : distance (cell b n x)/16 < (width (cell b n x):ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← div_eq_inv_mul,le_div_iff₀ hn'] at hn
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [hn,hl]

end UniqueCFT.Radial.Mark
end
