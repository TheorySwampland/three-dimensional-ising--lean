module

public import UniqueCFT.Conformal.Pressure.Average.Endpoint
public import UniqueCFT.Conformal.Pressure.Average.Pairing
import Mathlib.Tactic.Ring

/-! The exact form energy of a right interval average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory Complex
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)} {r : ℝ}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

variable [CompleteSpace H]

theorem rightEnergy_tendsto (hr : 0 < r) (v : H) :
    Tendsto (fun u => loss A (average U r v) u / u) (𝓝[>] 0)
      (𝓝 (rightEnergy U r v)) := by
  rw [← endpoint_energy h hr]
  exact average_loss_tendsto h hr v

theorem rightEnergy_nonneg (hr : 0 < r) (v : H) :
    0 ≤ rightEnergy U r v := by
  apply ge_of_tendsto (rightEnergy_tendsto h hr v)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact div_nonneg (loss_nonneg h _ (show 0 < u from hu).le) (show 0 < u from hu).le

theorem rightEnergy_bound (hr : 0 < r) (v : H) :
    rightEnergy U r v ≤ 2 * ‖v‖^2 / r := by
  rw [← endpoint_energy h hr, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
  refine (le_abs_self _).trans ((abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
  refine (mul_le_mul (average_norm hr v) (norm_sub_le _ _) (norm_nonneg _)
    (norm_nonneg _)).trans ?_
  rw [(U r).norm_map]
  exact le_of_eq (by ring)

theorem cost_average (hr : 0 < r) (v : H) :
    cost A (average U r v) = ENNReal.ofReal (rightEnergy U r v) :=
  tendsto_nhds_unique (rate_tendsto h _) (ENNReal.tendsto_ofReal (rightEnergy_tendsto h hr v))

theorem cost_average_ne_top (hr : 0 < r) (v : H) :
    cost A (average U r v) ≠ ⊤ := by
  rw [cost_average h hr]
  exact ENNReal.ofReal_ne_top

end UniqueCFT.Entropy.Pressure
end
