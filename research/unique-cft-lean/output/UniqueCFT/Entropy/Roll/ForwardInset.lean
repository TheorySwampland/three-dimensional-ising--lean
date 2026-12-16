module

public import UniqueCFT.Geometry.Roll.ForwardPath
public import UniqueCFT.Entropy.Curve.Inset

/-! The unpunctured swept windows contract toward the initial center.
The unit circle will be removed only after proving duality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Geometry.Roll Filter Set Metric
open scoped Topology

variable {d κ k h : ℝ}

theorem Inset.front (hd : 0 < d) (hk : 0 ≤ k) (hh : h < 1) :
    Inset (frontSweep d k h) 0 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with s hs z hz
  rw [smul_zero,sub_zero]
  exact front_contract hd hk hh hs hz

theorem Inset.linear (hκ : κ ≤ 1) (hh : h < 1/2) :
    Inset (linearSweep κ h) 0 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with s hs z hz
  rw [smul_zero,sub_zero]
  exact linear_contract hκ hh hs hz

end UniqueCFT.Entropy.Sweep.Curve
end
