module

public import StressTensor.RadialAnalytic.Packet
public import StressTensor.RadialAnalytic.Interior
public import StressTensor.Shear.Matrix.Cluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real analyticity of the two-magnet state away from collision.
Keep one test fixed, and record the other one on a disjoint sphere
before multiplying. This uses only an L² analytic insertion and bounded
multiplication by the first, fixed test. -/

@[expose] public section
noncomputable section
namespace StressTensor.RadialAnalytic

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Joint Joint.Probe Shear.Element
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {c z : Point 2} {m : Space μ}

private theorem offset_inside (hr : 0 < r) (hz : radius (offset c r z) < 1/2) :
    insideAt z (r*(1/2)) ⊆ insideAt c r := by
  apply insideAt_subset
  have he : z-c = r • offset c r z := by rw [offset,smul_inv_smul₀ hr.ne']
  rw [he,radius_scale hr]
  linarith only [mul_lt_mul_of_pos_left hz hr]

theorem pair_project (hm : Mode hcf.1 Δ m) (hr : 0 < r) (hc : r+r ≤ radius c)
    (hR : r + radius c ≤ 4) (hz : radius (offset c r z) < 1/2)
    (hz' : radius z < 2) (hb : r + r*(1/2) ≤ radius z) :
    pair hμ hcf.1 m z =
      shell hcf.1 4 (packet (μ := μ) (point hμ hcf.1 m 0 r)
        ((r^Δ)⁻¹ • place hμ hcf.1 c r (fieldAt hμ hcf.1 Δ m (offset c r z)).val)) := by
  have hf : point hμ hcf.1 m 0 r ∈ localSpace μ (outsideAt c r) :=
    localSpace_mono μ (separated_ball (by rw [sub_zero]; exact hc))
      (point_inside hμ hcf.1 m 0 hr)
  have hg := localSpace_mono μ (offset_inside hr hz)
    (point_inside hμ hcf.1 m z (by positivity))
  have he := point_project hμ hcf hm hr (show (0:ℝ) < 1/2 by norm_num)
    (z := offset c r z) (by linarith only [hz]) c
  rw [offset_eq c hr] at he
  rw [pair_width hμ hcf hm hz' hr (by positivity) hb,cluster,
    shell_project hμ hcf hr (by norm_num) hR (point_bounded hμ hcf.1 hm 0 r) hf hg,he]

theorem pair_analytic_inside (hm : Mode hcf.1 Δ m) (hp : 0 < radius c) (hc : radius c < 2) :
    AnalyticAt ℝ (pair hμ hcf.1 m) c := by
  let r := radius c/4
  have hr : 0 < r := by unfold r; positivity
  have hr' : r+r ≤ radius c := by unfold r; linarith
  have hR : r + radius c ≤ 4 := by unfold r; linarith
  have hs : r + r*(1/2) < radius c := by unfold r; linarith
  have hb : Capped (μ := μ) (point hμ hcf.1 m 0 r) := point_bounded hμ hcf.1 hm 0 r
  obtain ⟨L,hL⟩ := packet_map hb
  let P := (place hμ hcf.1 c r).toContinuousLinearMap.comp (sphere μ).subtypeL
  let K := (shell hcf.1 4).comp (L.comp ((r^Δ)⁻¹ • P))
  have h := (K.analyticAt _).fun_comp (fieldAt_offset hμ hcf hm c r)
  have ht : Continuous radius := by unfold radius; fun_prop
  have hz : ∀ᶠ z in 𝓝 c, radius (offset c r z) < 1/2 := by
    apply (ht.continuousAt.comp (offset_analytic c r).continuousAt).eventually_lt_const
    simp [offset_center,radius_is_norm]
  apply h.congr
  filter_upwards [hz,ht.continuousAt.eventually_lt_const hc,
    ht.continuousAt.eventually_const_lt hs] with z hz₀ hz₁ hz₂
  rw [pair_project hμ hcf hm hr hr' hR hz₀ hz₁ hz₂.le,← hL]
  rfl

theorem pair_analytic (hm : Mode hcf.1 Δ m) :
    AnalyticAt ℝ (pair hμ hcf.1 m) (axis 0) :=
  pair_analytic_inside hμ hcf hm (by rw [radius_axis]; norm_num) (by rw [radius_axis]; norm_num)

end StressTensor.RadialAnalytic
end
