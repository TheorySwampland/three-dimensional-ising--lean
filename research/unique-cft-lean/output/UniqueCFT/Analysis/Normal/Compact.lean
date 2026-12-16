module

public import UniqueCFT.Analysis.Normal.Limit
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Positivity

/-! A differentiable map with relatively compact local image has
compact derivative. The proof uses a uniform difference quotient on
the entire unit ball and finite nets in the compact range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {x : E} {f : E → F} {V : Set E} {K : Set F}

theorem compact_derivative (hv : V ∈ 𝓝 x) (hd : DifferentiableAt ℂ f x)
    (hk : IsCompact K) (hm : MapsTo f V K) : IsCompactOperator (fderiv ℂ f x) := by
  let A := fderiv ℂ f x
  apply (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).mpr
  refine ⟨ball 0 1,ball_mem_nhds _ zero_lt_one,TotallyBounded.isCompact_of_isClosed
    (TotallyBounded.closure ?_) isClosed_closure⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hv (hd.hasFDerivAt.isLittleO.bound (half_pos hε)))
  let T : F → F := fun y => (r:ℂ)⁻¹ • (y-f x)
  have ht : Continuous T := continuous_const.smul (continuous_id.sub continuous_const)
  obtain ⟨S,hS,hc⟩ := Metric.totallyBounded_iff.mp (hk.image ht).totallyBounded
    (ε/2) (half_pos hε)
  refine ⟨S,hS,?_⟩
  rintro _ ⟨v,hv',rfl⟩
  let z := x+(r:ℂ) • v
  have hz : z ∈ ball x r := by
    unfold z
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hv')
  obtain ⟨hz',hh⟩ := hb hz
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hc (mem_image_of_mem T (hm hz')))
  refine mem_iUnion₂.mpr ⟨y,hy,mem_ball.mpr ((dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ (mem_ball.mp hy')).trans_eq (add_halves ε)))⟩
  change ‖f z - f x - A (z-x)‖ ≤ ε/2*‖z-x‖ at hh
  have he : z-x = (r:ℂ) • v := add_sub_cancel_left _ _
  rw [he,map_smul] at hh
  rw [dist_comm,dist_eq_norm]
  have he' : T (f z) - A v = (r:ℂ)⁻¹ • (f z - f x - (r:ℂ) • A v) := by
    rw [smul_sub,inv_smul_smul₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]
  change ‖T (f z) - A v‖ ≤ ε/2
  rw [he',norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,inv_mul_le_iff₀ hr]
  refine hh.trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_comm _ (ε/2)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le (mem_ball_zero_iff.mp hv').le)
    (half_pos hε).le

end UniqueCFT.NormalFamily
end
