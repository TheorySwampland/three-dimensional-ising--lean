module

public import UniqueCFT.Observation.MaskParameterBound
public import UniqueCFT.Observation.MaskGrid
public import UniqueCFT.Observation.TilingWindow
public import UniqueCFT.Observation.LayerData

/-! Bounds on both local parameters at every physical grid cell.
The same scale constraints suffice for each sign and each layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {N M K : ℕ} {r : ℝ} {s : Scale} {b : Point 2}

theorem center_mem_tile (hr : 0 < r) (z : Index) : center r z ∈ tile r z := by
  intro i
  unfold center
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  · exact mul_lt_mul_of_pos_right (by linarith) hr

theorem center_mem_cube (hN : 0 < N) (p : ↥(grid N K)) :
    center (width N p.val.1) p.val.2 ∈ cube (2 ^ K) :=
  gridMask_cell_subset hN 0 p (center_mem_tile (width_pos hN _) _)

theorem sqLength_center_le (hN : 0 < N) (hL : layerRadius K = s.L) (p : ↥(grid N K)) :
    sqLength (center (width N p.val.1) p.val.2) ≤ 3 * s.L ^ 2 := by
  apply sqLength_le_three
  intro i
  obtain ⟨ha, hb⟩ := center_mem_cube hN p i
  rw [← hL]
  exact abs_le.mpr ⟨ha, hb.le⟩

theorem width_eq_scale (hN : s.N = N) (k : ℕ) :
    width N k = layerRadius (k - 1) / s.N := by
  rw [hN]
  rfl

theorem width_mul_le (hN : s.N = N) (hL : layerRadius K = s.L) (p : ↥(grid N K)) :
    width N p.val.1 * s.M ≤ s.L := by
  have hk := (mem_grid.mp p.property).1
  have hp : layerRadius (p.val.1 - 1) ≤ layerRadius K :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [width_eq_scale hN, div_mul_eq_mul_div, div_le_iff₀ s.N_pos]
  exact mul_le_mul (hp.trans_eq hL) s.hMN s.M_pos.le s.L_pos.le

/-- Exact local parameter on a physical cell. -/
def gridParameter (N : ℕ) (p : Position) (b : Point 2) : Point 2 :=
  localParameter b (center (width N p.1) p.2) (width N p.1)

/-- Linearized parameter used by the reflection argument. -/
def signedParameter (N : ℕ) (p : Position) (b : Point 2) : Point 2 := width N p.1 • b

theorem center_denom_lower (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K)) :
    1 / 2 ≤ specialDenom b (center (width N p.val.1) p.val.2) := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  exact specialDenom_lower s.hh.le s.L_pos.le hsmall hb (sqLength_center_le hn hL p)

/-- The cellwise comparison costs one power of the physical width. -/
theorem gridParameter_error (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K)) :
    radius (gridParameter N p b - signedParameter N p b) ≤
      3 * (width N p.val.1 * s.L * s.h ^ 2) := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  exact radius_localParameter_sub_le (center_denom_lower hN hL hsmall hb p)
    (width_pos hn _).le s.L_pos.le hb (sqLength_center_le hn hL p)

theorem radius_gridParameter_le (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K)) :
    radius (gridParameter N p b) ≤ 2 * width N p.val.1 * s.h := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  exact radius_localParameter_le (center_denom_lower hN hL hsmall hb p)
    (width_pos hn _).le s.hh.le hb

theorem radius_signedParameter (hN : s.N = N) (hb : sqLength b = s.h ^ 2)
    (p : ↥(grid N K)) :
    radius (signedParameter N p b) = width N p.val.1 * s.h := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  exact radius_smul_of_sqLength (width_pos hn _).le s.hh.le hb

theorem radius_signedParameter_sub (hN : s.N = N) (hb : sqLength b = s.h ^ 2)
    (p : ↥(grid N K)) :
    radius (signedParameter N p b - signedParameter N p (-b)) =
      2 * (width N p.val.1 * s.h) := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  have hw := width_pos hn p.val.1
  rw [signedParameter, signedParameter, smul_neg, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul, radius_smul_of_sqLength (by positivity) s.hh.le hb, mul_assoc]

/-- The admissible parameter ball of radius c/M contains both parameters
when the outer-scale smallness condition holds. -/
theorem parameters_in_ball {c : ℝ} (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c)
    (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K)) :
    radius (gridParameter N p b) ≤ c / s.M ∧ radius (signedParameter N p b) ≤ c / s.M := by
  have hr : 2 * width N p.val.1 * s.h ≤ c / s.M := by
    rw [le_div_iff₀ s.M_pos]
    calc
      _ = 2 * (s.h * (width N p.val.1 * s.M)) := by ring
      _ ≤ 2 * (s.h * s.L) := by
        have := s.hh
        gcongr
        exact width_mul_le hN hL p
      _ ≤ c := hc
  refine ⟨(radius_gridParameter_le hN hL hsmall hb p).trans hr, ?_⟩
  rw [radius_signedParameter hN hb]
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  exact le_trans (by linarith [mul_pos (width_pos hn p.val.1) s.hh]) hr

end UniqueCFT.Observation.Tiling
end
