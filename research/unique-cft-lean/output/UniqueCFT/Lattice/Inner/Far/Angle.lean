module

public import UniqueCFT.Lattice.Inner.Far.Point
public import UniqueCFT.Entropy.Inner.Far.Polar
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The four-entropy integral pays the whole selected angular slice
up to a fixed multiple of the far straight charge. The common cost
is independent of the sector edge, the radius and the tangent law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Metric Real UniqueCFT.Entropy.Sweep.Inner.Polygon QFTModel.Ising3D
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion

variable (ν : CriticalState) {β b θ m t : ℝ}


theorem angle_bound (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc 0 (β/4)) (t : ℝ) :
    let r := exp t
    let m := 8*reach b
    let P := back m (tilt b) r
    let R := outgoing m (tilt b) (3*β/8) (skew β) r
    r^2 * (∫ θ in Sector.core (β/4) b,
      rootCost (planeEntropy ν) P (capPoint r 0 θ) -
      rootCost (planeEntropy ν) (P ∪ R) (capPoint r 0 θ)) ≤
    r^2 * (∫ θ in Ioo (-π) π, fourPrice (planeEntropy ν) P R (capPoint r 0 θ)) +
      8/β * farLog ν (1/128) β t := by
  intro r m P R
  have hp : Window P := window_back _ _ _
  have hq : Window R := window_outgoing _ _ _ _ _
  have hm : 0 ≤ m := mul_nonneg (by norm_num) (rpow_nonneg hb.1.le _)
  have he : β ∈ Ioc (0:ℝ) 1 := ⟨hβ.1,by linarith only [hβ.2]⟩
  have hs : Sector.core (β/4) b ⊆ Ioo (-π) π := by
    intro θ hθ
    have hx := Sector.core_subset hb.1 hθ
    exact ⟨(neg_lt_zero.mpr pi_pos).trans hx.1,by linarith only [hx.2,hβ.2,pi_gt_three]⟩
  have hi := armGain_integrable (planeEntropy_siteBound ν) hp hq r
  have hj := (four_integrable (planeEntropy_siteBound ν) hp hq r).const_mul (r^2)
  obtain ⟨hk,hv⟩ := fullPay_mass ν hβ.1 b t
  have hl := (Integrable.indicator hi (show MeasurableSet (Sector.core (β/4) b) from measurableSet_Ioc)).const_mul (r^2)
  have hu := integral_mono_ae hl (Integrable.add hj hk.integrableOn)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hθ => point_pay ν he hb hθ hm t)
  simp only [Pi.add_apply] at hu
  rw [integral_add hj hk.integrableOn,integral_const_mul,integral_const_mul,
    setIntegral_indicator (show MeasurableSet (Sector.core (β/4) b) from measurableSet_Ioc),
    inter_eq_right.mpr hs] at hu
  have ht := setIntegral_le_integral (s := Ioo (-π) π) hk
    (.of_forall fun θ => (fullPay_parts ν hβ.1 b t θ).1)
  exact hu.trans (add_le_add_right (ht.trans_eq hv) _)

end UniqueCFT.Entropy.Sweep.Inner.Far
end
