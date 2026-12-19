module

public import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Move
public import StressTensor.Shear.Exterior
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial slope takes its exact energy value on an inner mode
paired with any exterior record. In particular the degree-three
profile tested by the original sphere vector reads three times its
squared norm, independently of the chosen inner radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp log)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ b d s t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x : Space μ} {G : Ambient μ}

include hμ

private theorem mode_pair (ht : 0 ≤ t) (hx : Mode hcf.1 d x)
    (hG : G ∈ localSpace μ (outside 1)) :
    ⟪move hcf.1 t x.val, G⟫ = exp (-t*d) * ⟪x.val, G⟫ := by
  have hF : x.val ∈ localSpace μ (inside (exp (-(0:ℝ)))) := by
    simpa only [neg_zero, Real.exp_zero] using below_inside μ x.property
  have hu : shell hcf.1 1 x.val = x := by
    simpa only [Real.log_one, neg_zero, move_zero] using shell_at hcf.1 1 x
  rw [move_buffer hμ hcf (b := 0) (by rwa [zero_add] : 0 ≤ 0 + t) hF hG,
    zero_add, neg_zero, Real.exp_zero, hu, hx _ ht, real_inner_smul_left x _ _,
    shell_apply, Real.log_one, move_zero, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem slope_mode_pair (hb : 0 < b) (hs : 0 < s) (hle : s ≤ exp (-b)) (hx : Mode hcf.1 d x)
    (hG : G ∈ localSpace μ (outside 1)) :
    slope hcf.1 b ((s^d)⁻¹ • move hcf.1 (-log s) x.val) G = d * ⟪x.val, G⟫ := by
  have hi := move_inside hcf.1 (below_inside μ x.property) (-log s)
  rw [neg_neg, Real.exp_log hs, mul_one] at hi
  have hF : (s^d)⁻¹ • move hcf.1 (-log s) x.val ∈ localSpace μ (inside (exp (-b))) :=
    Submodule.smul_mem _ _ (Shear.inside_mono hle hi)
  have hl := Real.log_le_log hs hle
  rw [Real.log_exp] at hl
  apply neg_injective
  apply (move_slope hμ hcf hb hF hG).unique
  have he : HasDerivAt (fun t : ℝ => exp (-t*d) * ⟪x.val, G⟫) (-(d * ⟪x.val, G⟫)) 0 := by
    simpa only [Pi.neg_apply, neg_zero, zero_mul, Real.exp_zero, one_mul, neg_mul] using
      (((hasDerivAt_id' (0 : ℝ)).neg.mul_const d).exp.mul_const ⟪x.val, G⟫)
  apply he.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (neg_neg_of_pos hb)] with t ht
  rw [map_smul, real_inner_smul_left _ G _, ← move_add,
    mode_pair hμ hcf (show 0 ≤ t + -log s by linarith only [ht, hl]) hx hG,
    ← mul_assoc, Real.rpow_def_of_pos hs, ← Real.exp_neg, ← Real.exp_add,
    show -(log s * d) + -(t + -log s) * d = -t*d by ring]

theorem slope_mode (hb : 0 < b) (hs : 0 < s) (hle : s ≤ exp (-b)) (hx : Mode hcf.1 d x) :
    slope hcf.1 b ((s^d)⁻¹ • move hcf.1 (-log s) x.val) x.val = d * ‖x‖^2 := by
  rw [slope_mode_pair hμ hcf hb hs hle hx (below_outside μ x.property),
    real_inner_self_eq_norm_sq]
  rfl

theorem slope_mode_three (hb : 0 < b) (hs : 0 < s) (hle : s ≤ exp (-b))
    (hx : Mode hcf.1 3 x) :
    slope hcf.1 b (Shear.profile hcf.1 x s) x.val = 3 * ‖x‖^2 := by
  simpa only [Shear.profile, Real.rpow_ofNat] using slope_mode hμ hcf hb hs hle hx

end StressTensor.IsingIII.RadialSpin.Odd
end
