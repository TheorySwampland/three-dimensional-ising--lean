module

public import UniqueCFT.Conformal.Deformation.Dose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Two-sided control of the observation strength around any unfrozen cell.
The window may intersect a layer interface, so the amplitude need not be
constant there. The frozen strip ensures positivity up to the window edge.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {c : G.CellIndex} {x : Space}


private theorem outer_width {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (outer N k : ℝ) * Tiling.width N k = 2 ^ k := by
  cases k with
  | zero => simp [outer, Tiling.inner, Tiling.width, hN.ne']
  | succ k =>
    simp only [outer, Tiling.inner, Nat.succ_ne_zero, ↓reduceIte, Tiling.width, Nat.succ_sub_one,
      Nat.cast_add, pow_succ]
    field_simp
    ring

theorem mem_chartWindow_iff :
    x ∈ G.chartWindow c ↔ ‖x - G.centerAt c‖ ≤ G.M * G.chartWidth c := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (G.chartWidth_pos c).le)]
  exact Iff.rfl

namespace ChartBounds

variable (hg : G.ChartBounds)
include hg

theorem window_subset_cube (hc : c.val ∉ frozen G.N G.M G.K) :
    G.chartWindow c ⊆ cube (2 ^ G.K) := by
  intro x hx
  have hn := locate_near (G.chartWidth_pos c) (show x ∈ Tiling.Window (G.chartWidth c) G.M c.val.2 from hx)
  have hm := hg.thin
  have ho : G.N ≤ outer G.N c.val.1 := Nat.le_add_left _ _
  have hl := (mem_grid.mp c.property).1
  rcases eq_or_lt_of_le hl with he | he
  · have hb : c.val.2 ∈ Tiling.box (outer G.N c.val.1 - 2 * G.M) := by
      by_contra hn
      rw [he] at hn
      exact hc (Finset.mem_filter.mpr ⟨c.property, he, hn⟩)
    have h := Tiling.box_mono (show outer G.N c.val.1 - 2 * G.M + G.M ≤ outer G.N c.val.1 by omega)
      (hn.mem_box_add hb)
    have hu := (locate_mem_box (G.chartWidth_pos c) _).mp h
    rw [← he, ← outer_width G.N_pos]
    exact hu
  · have hb : c.val.2 ∈ Tiling.box (outer G.N c.val.1) := (Finset.mem_sdiff.mp
      (mem_grid.mp c.property).2).1
    have h := Tiling.box_mono (show outer G.N c.val.1 + G.M ≤ 2 * outer G.N c.val.1 by omega)
      (hn.mem_box_add hb)
    have hu := (locate_mem_box (G.chartWidth_pos c) _).mp h
    rw [chartWidth, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, outer_width G.N_pos, mul_comm,
      ← pow_succ] at hu
    exact cube_mono (pow_le_pow_right₀ (by norm_num) he) hu

theorem dose_lower (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2)
    (hc : c.val ∉ frozen G.N G.M G.K) (hx : x ∈ G.chartWindow c) :
    1 / 4 ≤ G.dose x * G.chartWidth c ^ (3 / 2 - Δ) := by
  obtain ⟨j, hj, hxj⟩ := exists_region _ (hg.window_subset_cube hc hx)
  have hcomp : patchRadius j ≤ 4 * patchRadius c.val.1 := by
    by_cases h : j = 0
    · simp only [h, patchRadius, Nat.zero_sub, pow_zero]
      have hn := patchRadius_ge_one c.val.1
      unfold patchRadius at hn
      linarith only [hn]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h₁ : patchRadius (k + 1) ≤ ‖x‖ := le_norm_of_not_cube hxj.2
    have hm : (G.M : ℝ) ≤ G.N := Nat.cast_le.mpr (by have := hg.thin; omega)
    have h₂ : (G.M : ℝ) * G.chartWidth c ≤ patchRadius c.val.1 := by
      change _ * (patchRadius c.val.1 / G.N) ≤ _
      have hN := G.N_pos
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (G.N : ℝ)), mul_comm _ (G.N : ℝ)]
      exact mul_le_mul_of_nonneg_right hm (zero_le_one.trans (patchRadius_ge_one _))
    have h₃ : ‖G.centerAt c‖ ≤ 2 * patchRadius c.val.1 := patchCenter_norm_le G.N_pos c.property
    linarith only [h₁, h₂, h₃, mem_chartWindow_iff.mp hx,
      norm_sub_norm_le x (G.centerAt c), patchRadius_ge_one c.val.1]
  have hj' := width_pos G.N_pos j
  have hw := G.chartWidth_pos c
  have hdiv : Tiling.width G.N j / G.chartWidth c ≤ 4 := by
    rw [div_le_iff₀ hw]
    change patchRadius j / G.N ≤ 4 * (patchRadius c.val.1 / G.N)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcomp (Nat.cast_nonneg _)
  rw [dose, layerDose_eq G.N Δ hj hxj,
    show Δ - 3/2 = -(3/2 - Δ) by ring, Real.rpow_neg hj'.le, mul_comm, ← div_eq_mul_inv,
    ← Real.div_rpow hw.le hj'.le, ← inv_div (Tiling.width G.N j) (G.chartWidth c),
    Real.inv_rpow (by positivity), ← one_div]
  exact one_div_le_one_div_of_le (by positivity) ((Real.rpow_le_rpow (by positivity)
    hdiv (sub_nonneg.mpr hhi)).trans (Real.rpow_le_self_of_one_le (by norm_num) (by linarith)))

omit hg in
theorem dose_square_eq (G : AlignedGrid ν p μ Δ f s) (c : G.CellIndex) (x : Space) :
    G.dose x ^ 2 = (G.dose x * G.chartWidth c ^ (3 / 2 - Δ)) ^ 2 *
      G.chartWidth c ^ (2 * Δ - 3) := by
  have hw := G.chartWidth_pos c
  rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hw.le, ← Real.rpow_add hw,
    show (3 / 2 - Δ) * ((2 : ℕ) : ℝ) + (2 * Δ - 3) = 0 by push_cast; ring,
    Real.rpow_zero, mul_one]

theorem dose_square_lower (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2)
    (hc : c.val ∉ frozen G.N G.M G.K) (hx : x ∈ G.chartWindow c) :
    (1 / 16) * G.chartWidth c ^ (2 * Δ - 3) ≤ G.dose x ^ 2 := by
  have hw := G.chartWidth_pos c
  rw [dose_square_eq G c]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact le_trans (by norm_num : 1 / (16 : ℝ) ≤ (1 / 4) ^ 2)
    (pow_le_pow_left₀ (by norm_num) (hg.dose_lower hlo hhi hc hx) 2)

theorem dose_square_upper (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2)
    (hx : ‖x - G.centerAt c‖ ≤ 2 * (G.M * G.chartWidth c)) :
    G.dose x ^ 2 ≤ 16 * G.chartWidth c ^ (2 * Δ - 3) := by
  have hw := G.chartWidth_pos c
  rw [dose_square_eq G c]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨h₁, h₂⟩ := Deformation.chart_dose_bound hg hlo hhi c hx
  exact (pow_le_pow_left₀ h₁ h₂ 2).trans (by norm_num)

theorem masked_dose_square_upper (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) (A : Set Space)
    (hx : ‖x - G.centerAt c‖ ≤ 2 * (G.M * G.chartWidth c)) :
    (A.indicator G.dose x) ^ 2 ≤ 16 * G.chartWidth c ^ (2 * Δ - 3) := by
  by_cases h : x ∈ A
  · rw [Set.indicator_of_mem h]
    exact hg.dose_square_upper hlo hhi hx
  · rw [Set.indicator_of_notMem h, zero_pow (by decide : 2 ≠ 0)]
    have hw := G.chartWidth_pos c
    positivity

end ChartBounds

end UniqueCFT.Observation.Spin.AlignedGrid
end
