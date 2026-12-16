module

public import UniqueCFT.Lattice.Report.Arc.Separation.Collective
public import UniqueCFT.Lattice.Report.Arc.Far.Bundle
public import UniqueCFT.Lattice.Report.Arc.Taper
public import UniqueCFT.Analysis.Rigidity.Profile.Grid
public import UniqueCFT.Analysis.Rigidity.Profile.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The separated product estimate in physical profile coordinates.
The exponent of the diameter is fixed before the desired order of
decay, including at configurations near the collision set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Rigidity.Profile
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem nonneg (x : Config ι) : 0 ≤ (separation ι).val x :=
  le_separation_iff.mpr fun _ _ _ => dist_nonneg

def profile (ι : Type*) [Fintype ι] [DecidableEq ι] [Nontrivial ι] :
    Separation.Scale (Grid (ι × Fin 3)) where
  extent := extent
  gap z := 1+(separation ι).val (realPoint z)
  wide _ := le_add_of_nonneg_right (norm_nonneg _)
  apart _ := le_add_of_nonneg_right (nonneg _)

def spread (x : Grid (ι × Fin 3)) : ℕ := ⌊(separation ι).val (realPoint x)⌋₊

omit [Nontrivial ι] [DecidableEq ι] in
def reach (x : Grid (ι × Fin 3)) : ℕ := ⌊‖realPoint x‖⌋₊

omit [Nontrivial ι] [DecidableEq ι] in
theorem reach_bound (x : Grid (ι × Fin 3)) (i : ι) :
    latticeRadius (placeGrid x i) ≤ reach x := by
  apply Nat.le_floor
  rw [← real_norm,realPoint_placeGrid]
  exact place_norm_le _ _

omit [Nontrivial ι] [DecidableEq ι] [Fintype ι] in
theorem pair_distance (x : Grid (ι × Fin 3)) (i j : ι) :
    (latticeRadius (placeGrid x i - placeGrid x j) : ℝ) =
      dist (place (realPoint x) i) (place (realPoint x) j) := by
  rw [←real_norm,sub_eq_add_neg,real_add,real_neg,←sub_eq_add_neg,←dist_eq_norm,
    realPoint_placeGrid,realPoint_placeGrid]

theorem spread_bound (x : Grid (ι × Fin 3)) {i j : ι} (h : i ≠ j) :
    spread x ≤ latticeRadius (placeGrid x i - placeGrid x j) := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [pair_distance]
  exact (Nat.floor_le (nonneg (realPoint x))).trans
    ((le_separation_iff (ι := ι)).mp le_rfl i j h)

theorem spread_near : near (profile ι) spread := by
  refine ⟨2,zero_le_two,fun i => ?_⟩
  change 1+(separation ι).val (realPoint i) ≤ _
  have h : (separation ι).val (realPoint i) < (spread i : ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [h,Nat.cast_nonneg (α := ℝ) (spread i)]

theorem reach_short : Short (profile ι) reach := by
  refine Scale.coarse_iff.mpr ⟨1,1,zero_le_one,fun z => ?_⟩
  rw [Nat.abs_cast,pow_one,one_mul]
  exact (Nat.floor_le (norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

theorem spread_short : Short (profile ι) spread := by
  refine Scale.coarse_iff.mpr ⟨1,2,zero_le_two,fun z => ?_⟩
  rw [Nat.abs_cast,pow_one]
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  have h := Nat.cast_le (α := ℝ) |>.mpr (spread_bound z hij)
  rw [pair_distance,dist_eq_norm] at h
  have ht := h.trans (norm_sub_le _ _)
  change _ ≤ 2*(1+‖realPoint z‖)
  linarith only [ht,place_norm_le (realPoint z) i,place_norm_le (realPoint z) j]

variable {Y A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

omit [DecidableEq ι] [Nontrivial ι] in
theorem bundle_univ (F : ι → Local A Y) : bundle Finset.univ F = Far.bundle F :=
  eval_ext fun x => by rw [eval_bundle,Far.eval_bundle]

variable [Fintype Y] {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

theorem many (h : Posterior.Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (ho : Odd n) (J : ι → Local A Y) :
    let R := Posterior.reverse w a q T
    (profile ι).Rows (fun x => R (Far.bundle (fun i => shiftA A Y (n • placeGrid x i) (J i))) -
      Far.bundle (fun i => shiftA A Y (placeGrid x i) (R (J i)))) := by
  have hu := collective (s := profile ι) (z := placeGrid) h hc ho Finset.univ J spread_near
    spread_short reach_short (fun i _ x => reach_bound x i)
    (fun _ _ _ _ hij x => spread_bound x hij)
  simpa only [marks,bundle_univ] using hu

end UniqueCFT.Report.Arc.Separation
end
