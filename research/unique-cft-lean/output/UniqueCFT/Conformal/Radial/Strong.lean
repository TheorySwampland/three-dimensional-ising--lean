module

public import UniqueCFT.Conformal.Radial.Dilation
public import UniqueCFT.Geometry.Generator
import UniqueCFT.Conformal.Diamond.ScaleGroup

/-! Strong continuity, adjoints and support of the dilation action
in the whole real sample space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter Set QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hermiteBasis)
open Real (exp exp_pos)
open scoped Topology RealInnerProductSpace

theorem radius_scale {r : ℝ} (hr : 0 < r) (x : Point 2) :
    radius (r • x) = r * radius x := by
  apply (sq_eq_sq₀ (show 0 ≤ radius (r • x) from Real.sqrt_nonneg _)
    (mul_nonneg hr.le (show 0 ≤ radius x from Real.sqrt_nonneg _))).mp
  rw [radius_sq,sqLength_smul,mul_pow,radius_sq]

variable {μ : FieldLaw} {Δ t : ℝ} {x : Ambient μ} (hs : IsScaleCovariant μ Δ)

theorem move_tendsto (x : Ambient μ) : Tendsto (fun t => move hs t x) (𝓝 0) (𝓝 x) := by
  refine tendsto_pullback continuous_fieldCoordinate.measurable coordinate_comap.ge
    (sample_preserving hs) (fun ω => ?_) x
  refine tendsto_pi_nhds.mpr fun i => ?_
  change Tendsto (fun t => sample Δ t ω (hermiteBasis i)) _ _
  simp only [sample_apply]
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.tendsto (0:ℝ))
  exact (ω.continuous.tendsto _).comp ((Diamond.scaleTest_tendsto Δ (hermiteBasis i)).comp hn)

theorem move_continuous (x : Ambient μ) : Continuous (fun t => move hs t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht : Tendsto (fun u : ℝ => u-t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.tendsto t).sub_const t
  refine ((move_tendsto hs (move hs t x)).comp ht).congr fun u => ?_
  rw [Function.comp_apply,← move_add,sub_add_cancel]

theorem move_inner (x y : Ambient μ) (t : ℝ) :
    ⟪move hs t x,y⟫ = ⟪x,move hs (-t) y⟫ := by
  rw [← (move hs t).inner_map_map x (move hs (-t) y),← move_add,add_neg_cancel,move_zero]

theorem localSpace_mono (μ : FieldLaw) : Monotone (localSpace μ) := by
  intro U V h x hx
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp hx).mono (localField_mono h))

theorem move_inside {r : ℝ} (hx : x ∈ localSpace μ (inside r)) (t : ℝ) :
    move hs t x ∈ localSpace μ (inside (exp (-t)*r)) := by
  refine localSpace_mono μ ?_ (move_local hs t hx)
  rintro _ ⟨p,hp,rfl⟩
  exact (radius_scale (exp_pos _) p).trans_lt (mul_lt_mul_of_pos_left hp (exp_pos _))

theorem move_outside {r : ℝ} (hx : x ∈ localSpace μ (outside r)) (t : ℝ) :
    move hs t x ∈ localSpace μ (outside (exp (-t)*r)) := by
  refine localSpace_mono μ ?_ (move_local hs t hx)
  rintro _ ⟨p,hp,rfl⟩
  exact (mul_lt_mul_of_pos_left hp (exp_pos _)).trans_eq (radius_scale (exp_pos _) p).symm

theorem inward (ht : 0 ≤ t) (hx : x ∈ localSpace μ (inside 1)) :
    move hs t x ∈ localSpace μ (inside 1) := by
  have hh := move_inside hs hx t
  rw [mul_one] at hh
  refine localSpace_mono μ ?_ hh
  exact fun _ hp => lt_of_lt_of_le hp (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

theorem outward (ht : 0 ≤ t) (hx : x ∈ localSpace μ (outside 1)) :
    move hs (-t) x ∈ localSpace μ (outside 1) := by
  have hh := move_outside hs hx (-t)
  rw [neg_neg,mul_one] at hh
  refine localSpace_mono μ ?_ hh
  exact fun _ hp => lt_of_le_of_lt (Real.one_le_exp_iff.mpr ht) hp

end UniqueCFT.Radial
end
