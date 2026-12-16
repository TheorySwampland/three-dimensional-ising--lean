module

public import UniqueCFT.Conformal.Deformation.PartitionGrid
public import UniqueCFT.Conformal.ObservationBoundLayer
public import UniqueCFT.Conformal.ObservationBoundChartGeometry

/-! The dose in a patch is normalized by the original observation width,
even when a finer grid is used for the deformations. Changing layers
costs a fixed factor, including on the enlarged local chart windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Tiling QFTInfra.Foundation QFTModel.Ising3D

variable {N M K k j : ℕ} {p : Position} {x : Space} {Δ : ℝ}

theorem patchRadius_of_region (hx : x ∈ region j) :
    max 1 ‖x‖ ≤ 2 * patchRadius j := by
  have h := norm_le_of_cube (by positivity) (region_subset _ hx)
  apply max_le
  · linarith [patchRadius_ge_one j]
  apply h.trans
  rw [patchRadius, mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- A working width comparable to the layer of x bounds the normalized
dose. The exterior, where the dose vanishes, is included. -/
theorem layerDose_bound (hN : 0 < N) (K : ℕ) (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2)
    (hx : patchRadius j ≤ 2 * max 1 ‖x‖) :
    0 ≤ layerDose N K Δ x * width N j ^ (3/2 - Δ) ∧
    layerDose N K Δ x * width N j ^ (3/2 - Δ) ≤ 4 := by
  by_cases hx' : x ∈ cube (2 ^ K)
  · obtain ⟨l, hl, he⟩ := exists_region K hx'
    have hcomp : patchRadius j ≤ 4 * patchRadius l := by
      linarith only [hx, patchRadius_of_region he]
    have hj := width_pos hN j
    have hl' := width_pos hN l
    have hw : width N j / width N l ≤ 4 := by
      rw [div_le_iff₀ hl']
      change patchRadius j / N ≤ 4 * (patchRadius l / N)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hcomp (Nat.cast_nonneg _)
    have hpow : Δ - 3/2 = -(3/2 - Δ) := by ring
    rw [layerDose_eq N Δ hl he, hpow, Real.rpow_neg hl'.le, mul_comm,
      ← div_eq_mul_inv, ← Real.div_rpow hj.le hl'.le]
    exact ⟨by positivity, (Real.rpow_le_rpow (by positivity) hw (sub_nonneg.mpr hhi)).trans
      (Real.rpow_le_self_of_one_le (by norm_num) (by linarith))⟩
  · rw [layerDose_zero N Δ hx', zero_mul]
    exact ⟨le_rfl, by norm_num⟩

/-- Global patch at a fine tiling width d/(kN). The factor on the dose
uses d/N and its bound stays the same as k increases. -/
theorem layerDose_on_patch (hN : 0 < N) (hk : 8 ≤ k)
    (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) (hp : p ∈ grid (k * N) K)
    (hx : ‖x - patchCenter (k * N) p‖ ≤ 4 * width (k * N) p.1) :
    0 ≤ layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ∧
    layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ≤ 4 :=
  layerDose_bound hN K hlo hhi
    (patchRadius_bounds (hk.trans (Nat.le_mul_of_pos_right k hN)) hp hx).1

/-- Local charts use a ball twice the window radius. A four-radius
buffer in the original layer leaves the same bound on this larger box. -/
theorem layerDose_on_window (hN : 0 < N) (hm : 4 * M ≤ N)
    (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) (hp : p ∈ grid N K)
    (hx : ‖x - patchCenter N p‖ ≤ 2 * (M * width N p.1)) :
    0 ≤ layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ∧
    layerDose N K Δ x * width N p.1 ^ (3/2 - Δ) ≤ 4 := by
  apply layerDose_bound hN K hlo hhi
  by_cases h : p.1 = 0
  · rw [patchRadius, h, Nat.zero_sub, pow_zero]
    linarith [le_max_left (1 : ℝ) ‖x‖]
  have hm' : (4 : ℝ) * M ≤ N := by exact_mod_cast hm
  have hr : 2 * (M * width N p.1) ≤ patchRadius p.1 / 2 := by
    change 2 * (M * (patchRadius p.1 / N)) ≤ _
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < N)]
    linarith only [mul_le_mul_of_nonneg_right hm'
      (zero_le_one.trans (patchRadius_ge_one p.1))]
  have hh := norm_sub_norm_le (patchCenter N p) x
  rw [norm_sub_rev] at hh
  linarith only [patchRadius_le_center hN hp h, hr, hx, hh, le_max_right (1 : ℝ) ‖x‖]

theorem chart_dose_bound {ν : CriticalState} {q : NormalizationTest}
    {μ : FieldLaw} {f : RealTest} {s : Scale} {G : Spin.AlignedGrid ν q μ Δ f s}
    (hg : G.ChartBounds) (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) (c : G.CellIndex)
    (hx : ‖x - G.centerAt c‖ ≤ 2 * (G.M * G.chartWidth c)) :
    0 ≤ G.dose x * G.chartWidth c ^ (3/2 - Δ) ∧
      G.dose x * G.chartWidth c ^ (3/2 - Δ) ≤ 4 :=
  layerDose_on_window G.N_pos hg.thin hlo hhi c.property hx

end UniqueCFT.Observation.Deformation
end
