module

public import UniqueCFT.Conformal.Radial.MarkFamily
public import UniqueCFT.Analysis.Rigidity.Profile.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A common intermediate radius for a finite configuration. At a
fixed separated configuration the physical mesh size and this
radius have reciprocal order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

namespace Mark

open Rigidity.Profile (cell site placeGrid realPoint site_cell_dist mesh_zero base_pos
  Config realPoint_site)
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {z : Rigidity.Profile.Grid (ι × Fin 3)} {x : Config ι} {b : ℕ}

def productWidth (z : Rigidity.Profile.Grid (ι × Fin 3)) : ℕ :=
  ⌊(Rigidity.Profile.separation ι).val (realPoint z) / 16⌋₊

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
theorem mark_point (z : Rigidity.Profile.Grid (ι × Fin 3)) (i : ι) :
    latticePoint 1 (placeGrid z i) = Rigidity.Profile.place (realPoint z) i := by
  funext j
  simp [latticePoint,placeGrid,Rigidity.Profile.place,realPoint]

theorem product_distance_nonneg (z : Rigidity.Profile.Grid (ι × Fin 3)) :
    0 ≤ (Rigidity.Profile.separation ι).val (realPoint z) :=
  Rigidity.Profile.le_separation_iff.mpr fun _ _ _ => dist_nonneg

theorem product_far (h : 10 ≤ productWidth z) :
    8*(productWidth z:ℝ) + 1 ≤ (Rigidity.Profile.separation ι).val (realPoint z) := by
  have hp : 10 ≤ (productWidth z:ℝ) := by exact_mod_cast h
  have hu : (productWidth z:ℝ) ≤ (Rigidity.Profile.separation ι).val (realPoint z) / 16 :=
    Nat.floor_le (div_nonneg (product_distance_nonneg z) (by norm_num))
  linarith only [hp,hu]

theorem product_spaced (h : 10 ≤ productWidth z) : Spaced (productWidth z) (placeGrid z) := by
  intro i j hij
  have he : latticePoint 1 (recenter (placeGrid z) i j) =
      latticePoint 1 (placeGrid z j) - latticePoint 1 (placeGrid z i) := by
    funext l
    simp [recenter,latticePoint]
  rw [he,mark_point,mark_point]
  exact (product_far h).trans (radius_separation _ j i hij.symm)

theorem product_radii (h : 10 ≤ productWidth z) :
    AdmissibleRadii (realPoint z) (fun _ => 1) := by
  have hp : 10 ≤ (productWidth z:ℝ) := by exact_mod_cast h
  exact fun i => ⟨one_pos,fun j hij =>
    (show (2:ℝ)*1 ≤ (Rigidity.Profile.separation ι).val (realPoint z) by
      linarith only [hp,product_far h]).trans (radius_separation _ i j hij)⟩

omit [DecidableEq ι] [Nontrivial ι] in
theorem product_site_limit (hb : 2 ≤ b) (x : Config ι) :
    Tendsto (fun j => site b j (cell b j x)) atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => site_cell_dist hb j x) (mesh_zero hb))

theorem product_width_limit (hb : 2 ≤ b) (hx : x ∈ (Rigidity.Profile.separation ι).region) :
    Tendsto (fun j => productWidth (cell b j x)) atTop atTop := by
  have hp : 0 < (Rigidity.Profile.separation ι).val x := hx
  have ht := tendsto_pow_atTop_atTop_of_one_lt
    (by exact_mod_cast (by omega : 1 < b) : (1:ℝ) < b)
  have he := ht.atTop_mul_pos hp
    (((Rigidity.Profile.separation ι).continuous.tendsto x).comp (product_site_limit hb x))
  refine tendsto_nat_floor_atTop.comp ((he.congr (f₂ := fun j =>
    (Rigidity.Profile.separation ι).val (realPoint (cell b j x))) ?_).atTop_div_const (by norm_num : (0:ℝ)<16))
  intro j
  rw [realPoint_site hb j,(Rigidity.Profile.separation ι).scale _ (pow_pos (base_pos hb) _)]
  rfl

theorem product_width_scale (hb : 2 ≤ b) (hx : x ∈ (Rigidity.Profile.separation ι).region) :
    ∀ᶠ j : ℕ in atTop, (b:ℝ)^j ≤
      (32 / (Rigidity.Profile.separation ι).val x) * (1 + (productWidth (cell b j x):ℝ)) := by
  have hp : 0 < (Rigidity.Profile.separation ι).val x := hx
  have hl := ((Rigidity.Profile.separation ι).continuous.tendsto x).comp (product_site_limit hb x)
  filter_upwards [hl.eventually_const_le (half_lt_self hp)] with j hj
  have hu : (Rigidity.Profile.separation ι).val (realPoint (cell b j x))/16 <
      (productWidth (cell b j x):ℝ) + 1 := Nat.lt_floor_add_one _
  rw [realPoint_site hb j,(Rigidity.Profile.separation ι).scale _ (pow_pos (base_pos hb) _)] at hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  simp only [Function.comp_apply] at hj
  linarith only [hu,mul_le_mul_of_nonneg_left hj (pow_pos (base_pos hb) j).le]

end Mark
end UniqueCFT.Radial
end
