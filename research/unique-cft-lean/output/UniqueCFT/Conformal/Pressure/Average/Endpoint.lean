module

public import UniqueCFT.Conformal.Pressure.Average.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The imaginary endpoint pairing is a symmetric real-time integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory Complex
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)} {r : ℝ}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

omit h in
private theorem im_symm (x y : H) : (⟪x,y⟫_ℂ).im = -(⟪y,x⟫_ℂ).im := by
  rw [← conj_im, inner_conj_symm]

omit h in
theorem endpoint_pair (v : H) (r t : ℝ) :
    (⟪U t v,U r v - v⟫_ℂ).im =
      (⟪v,U (r-t) v⟫_ℂ).im + (⟪v,U t v⟫_ℂ).im := by
  have hu : U r v = U t (U (r-t) v) := by
    rw [← show U (t+(r-t)) v = U t (U (r-t) v) by rw [U.add]; rfl,
      add_sub_cancel]
  rw [inner_sub_right, sub_im, hu, (U t).inner_map_map, im_symm (U t v) v, sub_neg_eq_add]

variable [CompleteSpace H]

theorem endpoint_energy (hr : 0 < r) (v : H) :
    r⁻¹ * (⟪average U r v, U r v - v⟫_ℂ).im = rightEnergy U r v := by
  let w := U r v - v
  let L : H →L[ℝ] ℝ := -(imCLM.comp ((innerSL ℂ w).restrictScalars ℝ))
  have hL (x : H) : L x = (⟪x,w⟫_ℂ).im := (im_symm x w).symm
  have he : (∫ t in (0 : ℝ)..r, (⟪U t v,w⟫_ℂ).im) = r * (⟪average U r v,w⟫_ℂ).im := by
    simp_rw [← hL]
    rw [L.intervalIntegral_comp_comm ((continuous_orbit h v).intervalIntegrable _ _),
      ← mul_average hr, map_smul, smul_eq_mul]
  have hc : Continuous (fun t => (⟪v,U t v⟫_ℂ).im) :=
    continuous_im.comp (continuous_const.inner (continuous_orbit h v))
  unfold w at he
  simp_rw [endpoint_pair] at he
  have hd : Continuous (fun t => (⟪v,U (r-t) v⟫_ℂ).im) :=
    hc.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_comp_sub_left
      (fun t => (⟪v,U t v⟫_ℂ).im), sub_self, sub_zero] at he
  unfold rightEnergy
  field_simp
  linarith only [he]

end UniqueCFT.Entropy.Pressure
end
