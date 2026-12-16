module

public import UniqueCFT.Lattice.Report.Arc.Far.Entry
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! Outer mark products have polynomial gauge growth in a growing
physical window. The estimate is independent of the auxiliary
radius used to remove the far tail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Separation
open Rigidity.Profile (Grid site placeGrid realPoint place_norm_le realPoint_site site_placeGrid
  base_pos base_one)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

structure Window (τ : Type*) [Fintype τ] (b A : ℕ) where
  k : ℕ
  y : Grid (τ × Fin 3)
  bound : ‖site b k y‖ ≤ ((b:ℝ)^k)^A

namespace Window

variable {τ : Type*} [Fintype τ] {b A : ℕ} {B Y : Type} [CommRing B] [Algebra ℝ B]

def scale (τ : Type*) [Fintype τ] (A : ℕ) (hb : 2 ≤ b) : Scale (Window τ b A) :=
  ⟨fun i => (b:ℝ)^i.k,fun _ => 1,
    fun _ => one_le_pow₀ (base_one hb).le,fun _ => le_rfl⟩

theorem short (A : ℕ) (hb : 2 ≤ b) (j : τ) :
    Short (scale τ A hb) (fun i => latticeRadius (placeGrid i.y j)) := by
  refine Scale.coarse_iff.mpr ⟨A+1,1,zero_le_one,fun i => ?_⟩
  have hp := pow_pos (base_pos hb) i.k
  change |(latticeRadius (placeGrid i.y j):ℝ)| ≤ 1 * ((b:ℝ)^i.k)^(A+1)
  rw [Nat.abs_cast,←real_norm,realPoint_site hb i.k,site_placeGrid,norm_smul_of_nonneg hp.le,
    one_mul,pow_succ']
  exact mul_le_mul_of_nonneg_left ((place_norm_le _ _).trans i.bound) hp.le

theorem single {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : ℕ) (hb : 2 ≤ b) (M : E →ₗ[ℝ] Local B Y) (T : Module.End ℝ E) (v : E) :
    (scale τ A hb).coarse.Rows (fun i => M ((T^i.k) v)) := by
  let e := Module.finBasis ℝ E
  let U := fun j (i : Window τ b A) => e.coord j ((T^i.k) v) • M (e j)
  have hu (j) : (scale τ A hb).coarse.Rows (U j) := by
    obtain ⟨Q,C,hC,h⟩ := Entry.matrix_growth hb T v (e.coord j)
    have hc : (scale τ A hb).coarse.Bound
        (fun i => e.coord j ((T^i.k) v)) :=
      Scale.coarse_iff.mpr ⟨Q,C,hC,fun i => h _⟩
    intro l p
    simp only [U,map_smul,map_smul_eq_mul,Real.norm_eq_abs]
    exact hc.abs.mul_const _
  refine (Scale.sum_rows Finset.univ hu).congr fun i => ?_
  simp only [U,←map_smul,←map_sum]
  exact congrArg M (e.sum_repr _)

theorem marks [FiniteDimensional ℝ B] {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A : ℕ) (hb : 2 ≤ b) (M : E →ₗ[ℝ] Local B Y)
    (T : Module.End ℝ E) (v : τ → E) :
    (scale τ A hb).coarse.Rows (fun i =>
      bundle (fun j => shiftA B Y (placeGrid i.y j) (M ((T^i.k) (v j))))) := by
  have hh (j : τ) : (scale τ A hb).coarse.Rows
      (fun i => shiftA B Y (placeGrid i.y j) (M ((T^i.k) (v j)))) :=
    (single A hb M T (v j)).translate (short A hb j)
  unfold bundle
  induction (Finset.univ : Finset τ).toList with
  | nil => exact (scale τ A hb).const_rows _
  | cons j t ih => exact (hh j).prod ih

end Window
end UniqueCFT.Report.Arc.Far
end
