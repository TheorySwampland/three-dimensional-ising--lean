module

public import UniqueCFT.Observation.TilingSubgrid
public import QFTModel.Ising3D.Definition
public import NonzeroQFT.EuclideanCutoff
import Mathlib.MeasureTheory.Function.Floor

/-! Microscopic samplers at a common mesh. The ordinary floor convention
and the all-even convention both move each physical point by at most one
mesh spacing in the sup norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)
open Observation.Tiling (tile volume_tile sampleSite sampleLabel evenIndex sampleSite_bounds)

/-- A measurable rule assigning a nearby spin to each physical point.
No translation or reflection invariance is required of this rule. -/
structure Grid (a : ℝ) where
  site : Point 2 → Site
  measurable : Measurable site
  close : ∀ x, ‖latticePoint a (site x) - x‖ ≤ a

variable {a : ℝ} {R : ℕ}

/-- The floor grid recovers the raw magnetization by cell integration. -/
def floorGrid (ha : 0 < a) : Grid a where
  site := translationSite a
  measurable := Measurable.of_eval fun _ => by unfold translationSite; fun_prop
  close := norm_latticePoint_translationSite_sub_le ha

/-- The centered all-even sublattice sampler used in the mirror argument. -/
def evenGrid (hR : 0 < R) : Grid (R : ℝ)⁻¹ where
  site := sampleSite R
  measurable := Measurable.of_eval fun _ => by
    unfold sampleSite evenIndex sampleLabel
    fun_prop
  close x := by
    have hR' : 0 < (R : ℝ) := by positivity
    apply (pi_norm_le_iff_of_nonneg (inv_pos.mpr hR').le).mpr
    intro i
    obtain ⟨h₁, h₂⟩ := sampleSite_bounds R x i
    change |(R : ℝ)⁻¹ * (sampleSite R x i : ℝ) - x i| ≤ (R : ℝ)⁻¹
    apply (mul_le_mul_iff_right₀ hR').mp
    rw [show ∀ y : ℝ, (R : ℝ) * |y| = |R * y| from fun y => by rw [abs_mul, abs_of_pos hR']]
    simp only [mul_sub, mul_inv_cancel_left₀ hR'.ne',
      mul_inv_cancel₀ hR'.ne']
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem floorGrid_fiber (ha : 0 < a) (z : Site) :
    {x | (floorGrid ha).site x = z} = tile a z := by
  ext x
  change (fun i => ⌊x i / a⌋) = z ↔ _
  simp only [funext_iff, Int.floor_eq_iff, le_div_iff₀ ha, div_lt_iff₀ ha, tile,
    Set.mem_ofPred_eq]

theorem volume_floorGrid_fiber (ha : 0 < a) (z : Site) :
    volume {x | (floorGrid ha).site x = z} = ENNReal.ofReal a ^ 3 := by
  rw [floorGrid_fiber, volume_tile]

theorem evenGrid_even (hR : 0 < R) (x : Point 2) (i : Fin 3) :
    Even ((evenGrid hR).site x i) :=
  Observation.Tiling.sampleSite_even R x i

theorem evenGrid_fiber (hR : 0 < R) (z : Site) :
    {x | (evenGrid hR).site x = evenIndex z} =
      Set.univ.pi (fun i => Set.Ico ((2 * (z i : ℝ) - 1) / R) ((2 * (z i : ℝ) + 1) / R)) := by
  have hR' : 0 < (R : ℝ) := by positivity
  ext x
  simp only [evenGrid, sampleSite, sampleLabel, evenIndex, Set.mem_ofPred_eq, funext_iff,
    mul_right_inj' (show (2 : ℤ) ≠ 0 by norm_num), Int.floor_eq_iff, Set.mem_pi,
    Set.mem_univ, forall_const, Set.mem_Ico]
  apply forall_congr'
  intro i
  rw [div_le_iff₀ hR', lt_div_iff₀ hR']
  constructor <;> intro h <;> constructor <;> linarith

theorem volume_evenGrid_fiber (hR : 0 < R) (z : Site) :
    volume {x | (evenGrid hR).site x = evenIndex z} =
      ENNReal.ofReal (2 / (R : ℝ)) ^ 3 := by
  rw [evenGrid_fiber, volume_pi_pi]
  have hs (i : Fin 3) :
      (2 * (z i : ℝ) + 1) / R - (2 * (z i : ℝ) - 1) / R = 2 / (R : ℝ) := by ring
  simp [Real.volume_Ico, hs]

end UniqueCFT.Sampling
end
