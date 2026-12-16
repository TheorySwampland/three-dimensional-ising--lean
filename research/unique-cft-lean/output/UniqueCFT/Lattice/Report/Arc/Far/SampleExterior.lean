module

public import UniqueCFT.Lattice.Report.Arc.Far.Sample
public import UniqueCFT.Analysis.Rigidity.Profile.Grid
public import UniqueCFT.Analysis.Rigidity.Profile.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every nonzero exterior summand is a separated lattice sample.
The cutoff has value one on each closed unit ball, so equality in
the exterior distance estimate causes no loss in the choice of width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Rigidity.Profile (Config Cutoff cell site place placeGrid realPoint separation
  separation_extend_iff exterior base_pos base_one realPoint_site)

namespace Sample

variable {J : Type*} [Fintype J] [DecidableEq J] [Nontrivial J]
    {χ ζ : Position → ℝ} {r s M S ε : ℝ} {A d b n : ℕ}
    {y : Rigidity.Profile.Grid (J × Fin 3)} {u : Site}

omit [Fintype J] [DecidableEq J] [Nontrivial J] in
theorem lattice_distance (hb : 2 ≤ b) (n : ℕ) (y : Rigidity.Profile.Grid (J × Fin 3))
    (u : Site) (j : J) :
    (latticeRadius (placeGrid y j - u) : ℝ) =
      (b:ℝ)^n * Dist.dist (site b n u) (place (site b n y) j) := by
  have he : realPoint (placeGrid y j - u) = realPoint (placeGrid y j) - realPoint u := by
    ext l
    simp [realPoint]
  rw [←real_norm,he,realPoint_site hb n (placeGrid y j),realPoint_site hb n u,
    ←smul_sub,norm_smul_of_nonneg (pow_pos (base_pos hb) _).le,dist_comm,dist_eq_norm]
  rfl

theorem lattice_gap (hχ : Cutoff χ r) (hb : 2 ≤ b) (he : 0 < ε)
    (hv : (r+1)*ε ≤ (separation J).val (site b n y))
    (hz : exterior χ (site b n y) ε (site b n u) ≠ 0) (j : J) :
    (b:ℝ)^n * ε ≤ (latticeRadius (placeGrid y j - u) : ℝ) := by
  rw [lattice_distance hb n]
  exact mul_le_mul_of_nonneg_left
    ((separation_extend_iff.mp (hχ.exterior_dist he hv hz)).2 j) (pow_pos (base_pos hb) _).le

omit [DecidableEq J] [Nontrivial J] in
theorem marked_size (hb : 2 ≤ b) (hy : ‖site b n y‖ ≤ M*((b:ℝ)^n)^A) (j : J) :
    (latticeRadius (placeGrid y j) : ℝ) ≤ M*((b:ℝ)^n)^(A+1) := by
  rw [←real_norm,realPoint_site hb n,norm_smul_of_nonneg (pow_pos (base_pos hb) _).le,
    Rigidity.Profile.site_placeGrid,pow_succ,←mul_assoc,mul_comm ((b:ℝ)^n)]
  exact mul_le_mul_of_nonneg_right ((Rigidity.Profile.place_norm_le _ _).trans hy)
    (pow_pos (base_pos hb) _).le

def of_exterior (hχ : Cutoff χ r) (hb : 2 ≤ b) (he : 0 < ε)
    (hw : 1 ≤ (b:ℝ)^n * ε) (hs : ε ≤ M*((b:ℝ)^n)^A)
    (hy : ‖site b n y‖ ≤ M*((b:ℝ)^n)^A) (hu : ‖site b n u‖ ≤ M*((b:ℝ)^n)^A)
    (hv : (r+1)*ε ≤ (separation J).val (site b n y))
    (hz : exterior χ (site b n y) ε (site b n u) ≠ 0) : Sample J M (A+1) where
  H := (b:ℝ)^n
  R := (b:ℝ)^n * ε
  u := u
  v := placeGrid y
  large := one_le_pow₀ (base_one hb).le
  wide := hw
  small := by
    rw [pow_succ,←mul_assoc,mul_comm ((b:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right hs (pow_pos (base_pos hb) _).le
  inside := by
    rw [←real_norm,realPoint_site hb n,norm_smul_of_nonneg (pow_pos (base_pos hb) _).le,
      pow_succ,←mul_assoc,mul_comm ((b:ℝ)^n)]
    exact mul_le_mul_of_nonneg_right hu (pow_pos (base_pos hb) _).le
  marked := marked_size hb hy
  dist := lattice_gap hχ hb he hv hz

def of_truncate (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hb : 2 ≤ b) (hd : 0 < d)
    (he : 0 < ε) (hs : ε ≤ S) (h₁ : (b:ℝ)^n ≤ ((b:ℝ)^n * ε)^d)
    (h₂ : s*S ≤ ((b:ℝ)^n)^A) (hx : ‖site b n y‖ + r*ε ≤ S)
    (hv : (r+1)*ε ≤ (separation J).val (site b n y))
    (hz : Rigidity.Profile.truncate χ ζ (site b n y) ε S (site b n u) ≠ 0) :
    Sample J 1 (A+1) := by
  have hH : 1 ≤ (b:ℝ)^n := one_le_pow₀ (base_one hb).le
  have hw : 1 ≤ (b:ℝ)^n * ε := by
    by_contra! ht
    exact (pow_lt_one₀ (mul_pos (pow_pos (base_pos hb) n) he).le ht hd.ne').not_ge
      (hH.trans h₁)
  have hS := he.trans_le hs
  have hM := (le_mul_of_one_le_left hS.le hζ.radius).trans h₂
  have hY := (le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans hχ.radius) he.le)).trans (hx.trans hM)
  have hU := (hζ.truncate_outer hS hz).trans h₂
  exact of_exterior hχ hb he hw (by simpa only [one_mul] using hs.trans hM)
    (by simpa only [one_mul] using hY) (by simpa only [one_mul] using hU) hv
    (left_ne_zero_of_mul hz)

end Sample
end UniqueCFT.Report.Arc.Far
end
