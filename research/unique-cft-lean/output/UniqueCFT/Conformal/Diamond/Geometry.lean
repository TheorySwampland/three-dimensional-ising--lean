module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import UniqueCFT.Geometry.Killing.Cone

/-! Geometry of long diamonds in three spacetime dimensions. The
Lorentzian convention is (+,−,−). The boost directions need only cover
one neighborhood of the future time axis on the unit hyperboloid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation Filter Geometry.Killing
open scoped Topology

/-- Unit time direction. -/
def time : Point 2 := ![1, 0, 0]

/-- The spatial coordinate directions. -/
def space (j : Fin 2) : Point 2 := Pi.single j.succ 1

/-- Spacetime pairing in signature (+,−,−). -/
def minkowski (x y : Point 2) : ℝ := x 0 * y 0 - x 1 * y 1 - x 2 * y 2

theorem minkowski_comm (x y : Point 2) : minkowski x y = minkowski y x := by
  unfold minkowski
  ring

@[simp] theorem minkowski_time (x : Point 2) : minkowski time x = x 0 := by
  simp [minkowski, time]

@[simp] theorem minkowski_space (j : Fin 2) : minkowski (space j) (space j) = -1 := by
  fin_cases j <;> norm_num [minkowski, space, Pi.single_apply]

@[simp] theorem time_zero : time 0 = 1 := rfl

@[simp] theorem space_zero (j : Fin 2) : space j 0 = 0 := by
  simp [space]

theorem minkowski_add (x y z : Point 2) :
    minkowski (x + y) z = minkowski x z + minkowski y z := by
  simp only [minkowski, Pi.add_apply]
  ring

theorem minkowski_smul (r : ℝ) (x y : Point 2) :
    minkowski (r • x) y = r * minkowski x y := by
  simp only [minkowski, Pi.smul_apply, smul_eq_mul]
  ring

theorem minkowski_diag_smul (r : ℝ) (x : Point 2) :
    minkowski (r • x) (r • x) = r ^ 2 * minkowski x x := by
  rw [minkowski_smul, minkowski_comm x, minkowski_smul, sq, mul_assoc]

theorem point_decomposition (x : Point 2) :
    x = x 0 • time + x 1 • space 0 + x 2 • space 1 := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, space, Pi.single_apply]
  fin_cases i <;> norm_num [time]

/-- All displacements with axis in the specified patch and proper
length greater than the cutoff. -/
def longCone (U : Set (Point 2)) (L : ℝ) : Set (Point 2) :=
  {a | ∃ n ∈ U, minkowski n n = 1 ∧ ∃ l : ℝ, 0 < l ∧ L < l ∧ a = l • n}

/-- Translations along the time axis eventually carry any finite
configuration into the permitted set of displacements. -/
theorem thick_longCone {U : Set (Point 2)} (hU : U ∈ 𝓝 time) (L : ℝ) :
    Thick (longCone U L) := by
  apply thick_of_ray (e := time)
  intro x
  let y := fun r : ℝ => time + r⁻¹ • x
  let c := fun r : ℝ => Real.sqrt (minkowski (y r) (y r))
  have hy : Tendsto y atTop (𝓝 time) := by
    simpa using ((show Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) from
      tendsto_inv_atTop_zero).smul_const x).const_add time
  have hd : Tendsto (fun r => minkowski (y r) (y r)) atTop (𝓝 1) := by
    have hc : Continuous (fun z => minkowski z z) := by unfold minkowski; fun_prop
    simpa only [Function.comp_def, minkowski_time, time_zero] using (hc.tendsto time).comp hy
  have hc : Tendsto c atTop (𝓝 1) := by simpa using hd.sqrt
  have hn : Tendsto (fun r => (c r)⁻¹ • y r) atTop (𝓝 time) := by
    simpa using (hc.inv₀ one_ne_zero).smul hy
  filter_upwards [hn.eventually_mem hU, hc.eventually_const_lt (show (1:ℝ) / 2 < 1 by norm_num),
    hd.eventually_const_lt zero_lt_one, eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (2 * L)] with r hnr hcr hdr hr hrl
  have hc' : 0 < c r := lt_trans (by norm_num) hcr
  refine ⟨_, hnr, ?_, r * c r, mul_pos hr hc', by nlinarith, ?_⟩
  · have he : c r ^ 2 = minkowski (y r) (y r) := Real.sq_sqrt hdr.le
    rw [minkowski_diag_smul, inv_pow, he, inv_mul_cancel₀ hdr.ne']
  · rw [mul_smul, smul_inv_smul₀ hc'.ne']
    simp only [y, smul_add, smul_inv_smul₀ hr.ne']

end UniqueCFT.Diamond
end
