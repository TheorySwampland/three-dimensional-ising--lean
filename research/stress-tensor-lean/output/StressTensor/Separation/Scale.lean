module

public import StressTensor.Separation.Readout
public import StressTensor.Mirror.Orient
public import StressTensor.Mirror.Puncture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical separation has length t times the radial parameter.
Absorb the fixed transfer and the spatial orientation into the test
functional, leaving the same standard planar state at every angle. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ t b r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {m : Space μ}

def rotationTransfer (g : Fin 4) (w : Point 2) (t b : ℝ) : Space μ →L[ℝ] Space μ :=
  (S hcf.1 (-Real.log (4*t/b))).comp (Mirror.orient hμ g w)

theorem rotationTransfer_vacuum (g : Fin 4) (w : Point 2) (t b : ℝ) :
    rotationTransfer hμ hcf g w t b (vacuum μ) = vacuum μ := by
  rw [rotationTransfer,ContinuousLinearMap.comp_apply,Mirror.orient_vacuum,
    transfer_constant hμ hcf]

theorem rotationTransfer_pair (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (g : Fin 4) (w : Point 2) (ht : 0 < t) (hb : 4*t ≤ b)
    (hr : 0 < r) (hr' : r ≤ 1) (u : ℂ) :
    rotationTransfer hμ hcf g w t b
      (S hcf.1 (-Real.log r) (Shear.Element.pair hμ hcf.1 m (planar u))) =
      S hcf.1 (-Real.log (4*(t*r)/b)) (Shear.Element.pair hμ hcf.1 m (act g (plane w u))) := by
  have hb' : 0 < b := (by positivity : 0 < 4*t).trans_le hb
  have ht' : 0 ≤ -Real.log (4*t/b) :=
    neg_nonneg.mpr (Real.log_nonpos (by positivity) ((div_le_one hb').mpr hb))
  have hr'' := neg_nonneg.mpr (Real.log_nonpos hr.le hr')
  rw [rotationTransfer,ContinuousLinearMap.comp_apply,Mirror.orient_S,
    Mirror.orient_pair hμ hcf hm hi,← S_add_apply hμ hcf ht' hr'',← neg_add,
    ← Real.log_mul (by positivity) hr.ne',div_mul_eq_mul_div,mul_assoc]

def displacement (g : Fin 4) (w : Point 2) (t : ℝ) (v : ℂ) :=
  t • act g (plane w v)

theorem displacement_radius (g : Fin 4) (w : Point 2) (ht : 0 < t) (v : ℂ) :
    radius (displacement g w t v) = t * ‖v‖ := by
  rw [displacement,radius_scale ht,Mirror.act_radius,plane_radius]

theorem displacement_analytic (g : Fin 4) (w : Point 2) (t : ℝ) :
    AnalyticAt ℝ (displacement g w t) 0 :=
  (analyticAt_const (v := t)).fun_smul
    ((Mirror.Puncture.analytic_act g _).fun_comp ((plane w).analyticAt _))

theorem act_offset (g : Fin 4) (z w : Point 2) (t : ℝ) (u : ℂ) :
    act g (offset z w t u) = act g z + displacement g w t u := by
  rw [offset,act_add,act_smul,displacement]

theorem act_offset_product (g : Fin 4) (z w : Point 2) (t r : ℝ) (u : ℂ) :
    act g (offset z w t ((r : ℂ)*u)) = act g z + (t*r) • act g (plane w u) := by
  rw [act_offset,displacement,← Complex.real_smul,map_smul,act_smul,mul_smul]

def distant (m : Space μ) (g : Fin 4) (w : Point 2) (t b : ℝ) (v : ℂ) :=
  (b^Δ)⁻¹ • fieldAt hμ hcf.1 Δ m (b⁻¹ • displacement g w t v)

theorem distant_analytic (hm : Mode hcf.1 Δ m) (g : Fin 4) (w : Point 2) (t b : ℝ) :
    AnalyticAt ℝ (distant hμ hcf m g w t b) 0 := by
  have ht := (analyticAt_const (v := b⁻¹)).fun_smul (displacement_analytic g w t)
  exact (analyticAt_const (v := (b^Δ)⁻¹)).fun_smul
    ((RadialAnalytic.fieldAt_analytic hμ hcf hm).fun_comp_of_eq ht
      (by simp [displacement,act_origin]))

end StressTensor.Separation
end
