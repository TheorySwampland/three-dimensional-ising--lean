module

public import UniqueCFT.Conformal.Radial.Insertion
public import UniqueCFT.Conformal.Radial.Along
public import UniqueCFT.Conformal.Radial.Regularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! To differentiate a translated insertion at the origin, first
compress it to a slightly eccentric sphere. Along the given direction
the translation is then a positive-time dilation of that sphere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r R q : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {c z : Point 2} {w : Space μ}

theorem transmit_around (hR : 0 < R) (hz : R + radius z ≤ 1)
    (hr : 0 < r) (hi : r + radius (c-z) ≤ R) (hq : 0 < q) (hq' : q ≤ 1)
    (w : Space μ) :
    transmit hμ hcf.1 (z+q • (c-z)) (q*r) w =
      transmit hμ hcf.1 z R (S hcf.1 (-Real.log q) ((sphere μ).orthogonalProjectionOnto
        (unplace hμ hcf.1 z R (place hμ hcf.1 c r w.val)))) := by
  have hu := unplace_inside hμ hcf.1 hR (localSpace_mono μ (insideAt_subset hi)
    (place_inside hμ hcf.1 c hr (below_inside μ w.property)))
  have ht := neg_nonneg.mpr (Real.log_nonpos hq.le hq')
  rw [S_project hμ hcf ht hu,transmit_project hμ hcf hR hz (inward hcf.1 ht hu),
    place_around hμ hcf.1 hq hr,transmit_apply]

private theorem line_inside (hz : R + radius z ≤ 1) (hi : r + radius (c-z) ≤ R)
    (hq : 0 < q) (hq' : q ≤ 1) (hR : 0 < R) :
    q*r + radius (z+q • (c-z)) ≤ 1 := by
  have h := radius_add z (q • (c-z))
  rw [radius_scale hq] at h
  have hb := (mul_le_mul_of_nonneg_left hi hq.le).trans (mul_le_of_le_one_left hR.le hq')
  rw [mul_add] at hb
  linarith only [hb,h,hz]

private theorem eccentric (v : Point 2) :
    ∃ b : ℝ, 0 < b ∧ 3/4 + radius (b • v) ≤ 1 ∧
      b + radius (-(b • v) - b • v) ≤ 3/4 := by
  have hv : 0 ≤ radius v := Real.sqrt_nonneg _
  let b : ℝ := 1/(4*(1+radius v))
  have hb : 0 < b := by unfold b; positivity
  have he : b * (4*(1+radius v)) = 1 := div_mul_cancel₀ _ (by positivity)
  refine ⟨b,hb,?_,?_⟩
  · rw [radius_scale hb]
    linarith only [hb,he]
  · rw [radius_sub,show b • v - -(b • v) = (2*b) • v by module,
      radius_scale (by positivity)]
    linarith only [hb,he]

private theorem along_vector {b : ℝ} (hb : 0 < b) (v : Point 2) (s : ℝ) :
    b • v + fraction b s • (-(b • v)-b • v) = s • v := by
  have he : fraction b s * (2*b) = b-s := div_mul_cancel₀ _ (by positivity)
  rw [show -(b • v)-b • v = -((2*b) • v) by module,smul_neg,smul_smul,he]
  module

theorem fieldAt_line_smooth (hw : Mode hcf.1 d w) (v : Point 2) :
    ContDiffAt ℝ 4 (fun s : ℝ => fieldAt hμ hcf.1 d w (s • v)) 0 := by
  obtain ⟨b,hb,hz,hi⟩ := eccentric v
  let z := b • v
  let c := -z
  let R : ℝ := 3/4
  have hR : 0 < R := by unfold R; norm_num
  let w' := (sphere μ).orthogonalProjectionOnto
    (unplace hμ hcf.1 z R (place hμ hcf.1 c b w.val))
  let f := fun s : ℝ => transmit hμ hcf.1 z R (lineAction hcf.1 d b s w')
  have hf : ContDiffAt ℝ 4 f 0 :=
    ((transmit hμ hcf.1 z R).contDiff.contDiffAt).comp 0
      ((lineAction_smooth hcf.1 (S_contDiffOn hμ hcf) hb d).clm_apply contDiffAt_const)
  apply hf.congr_of_eventuallyEq
  filter_upwards [fraction_small hb] with s hq
  rw [← along_vector hb v,fieldAt_eq hμ hcf hw (mul_pos hq.1 hb)
    (line_inside hz hi hq.1 hq.2 hR),transmit_around hμ hcf hR hz hb hi hq.1 hq.2]
  unfold f lineAction
  rw [smul_apply,map_smul]

end UniqueCFT.Radial
end
