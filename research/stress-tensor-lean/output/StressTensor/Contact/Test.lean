module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
public import UniqueCFT.Lattice.Observation.CellSupport
import UniqueCFT.Lattice.Report.Response.Block.Window
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! A common physical box and bounds for finitely many compact magnetic
tests and a symmetric tensor window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open UniqueCFT.Report.Response.Block (test_lipschitz slope)

variable {a R M : ℝ} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

structure TestBound (H : Point 2 → Tensor) (f : Fin m → RealTest) (R M : ℝ) : Prop where
  radius : 1 ≤ R
  constant : 1 ≤ M
  tensor : ∀ x i j, |H x i j| ≤ M
  magnetic : ∀ i x, |f i x| ≤ M
  variation : ∀ i x y, |f i x - f i y| ≤ M * dist x y
  tensor_zero : ∀ x, R < ‖x‖ → H x = 0
  magnetic_zero : ∀ i x, R < ‖x‖ → f i x = 0

private theorem common_bound {ι : Type} [Finite ι] (g : ι → ℝ) : ∃ M, ∀ i, g i ≤ M := by
  obtain ⟨M,hM⟩ := (Set.finite_range g).bddAbove
  exact ⟨M, fun i => hM (Set.mem_range_self i)⟩

theorem test_bound (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    ∃ R M, TestBound H f R M := by
  obtain ⟨R₁,h₁⟩ := hH.1.isCompact.isBounded.exists_norm_le
  choose r hr using fun i => (hf i).isCompact.isBounded.exists_norm_le
  obtain ⟨R₂,h₂⟩ := common_bound r
  let R := max 1 (max R₁ R₂)
  have hR₁ : R₁ ≤ R := (le_max_left ..).trans (le_max_right ..)
  have hR₂ : R₂ ≤ R := (le_max_right ..).trans (le_max_right ..)
  choose b hb using fun p : Fin 3 × Fin 3 =>
    hH.1.isCompact.exists_bound_of_continuousOn (hH.2.2 p.1 p.2).continuous.continuousOn
  obtain ⟨B,hB⟩ := common_bound b
  obtain ⟨F,hF⟩ := common_bound (fun i => SchwartzMap.seminorm ℝ 0 0 (f i))
  obtain ⟨L,hL⟩ := common_bound (fun i => (slope (f i) : ℝ))
  let M := max 1 (max B (max F L))
  have hM : 1 ≤ M := le_max_left ..
  have hB' : B ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hF' : F ≤ M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hL' : L ≤ M := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨R,M,le_max_left ..,hM,?_,?_,?_,?_,?_⟩
  · intro x i j
    by_cases hx : H x = 0
    · simp only [hx, Matrix.zero_apply, abs_zero]
      exact zero_le_one.trans hM
    rw [← Real.norm_eq_abs]
    exact (hb (i,j) x (subset_tsupport H hx)).trans ((hB _).trans hB')
  · intro i x
    rw [← Real.norm_eq_abs]
    exact (SchwartzMap.norm_le_seminorm ℝ (f i) x).trans ((hF i).trans hF')
  · intro i x y
    rw [← Real.dist_eq]
    exact ((test_lipschitz (f i)).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right ((hL i).trans hL') dist_nonneg)
  · intro x hx
    exact by_contra fun he => hx.not_ge ((h₁ x (subset_tsupport H he)).trans hR₁)
  · intro i x hx
    exact by_contra fun he =>
      hx.not_ge ((hr i x (subset_tsupport (f i) he)).trans ((h₂ i).trans hR₂))

def physicalBox (R a : ℝ) : Finset Site := box ⌊R / a⌋₊

theorem physical_norm (ha : 0 < a) (x : Site) :
    ‖latticePoint a x‖ = a * (latticeRadius x : ℝ) := by
  have hz : latticePoint a 0 = 0 := by ext; simp [latticePoint]
  simpa only [hz,dist_zero_right,sub_zero] using UniqueCFT.Observation.site_distance ha x 0

theorem mem_physicalBox (ha : 0 < a) {x : Site} :
    ‖latticePoint a x‖ ≤ R → x ∈ physicalBox R a := by
  rw [physical_norm ha]
  exact fun h => mem_box_iff_latticeRadius_le.mpr (Nat.le_floor ((le_div_iff₀' ha).mpr h))

theorem norm_physicalBox (ha : 0 < a) (hR : 0 ≤ R) {x : Site} (hx : x ∈ physicalBox R a) :
    ‖latticePoint a x‖ ≤ R := by
  rw [physical_norm ha, ← le_div_iff₀' ha]
  exact (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hx)).trans (Nat.floor_le (by positivity))

theorem TestBound.tensor_off (h : TestBound H f R M) (ha : 0 < a) (x : Site)
    (hx : x ∉ physicalBox R a) : H (latticePoint a x) = 0 :=
  h.tensor_zero _ (lt_of_not_ge fun he => hx (mem_physicalBox ha he))

theorem TestBound.magnetic_off (h : TestBound H f R M) (ha : 0 < a) (i : Fin m) (x : Site)
    (hx : x ∉ physicalBox R a) : f i (latticePoint a x) = 0 :=
  h.magnetic_zero i _ (lt_of_not_ge fun he => hx (mem_physicalBox ha he))

end StressTensor.Contact
end
