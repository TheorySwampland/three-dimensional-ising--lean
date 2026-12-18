module

public import StressTensor.Shear.Matrix.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact orthogonal and scaling covariance of the two-point state.
Both transformations take place on the original Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint.Probe
open Real (exp log)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ r s t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {m : Space μ} {z : Point 2} {A B : Ambient μ}

theorem point_reflect (hi : ∀ v, reflect hμ v m = m) (v z : Point 2) (r : ℝ) :
    reflectLp hμ v (point hμ hs m z r) = point hμ hs m ((mirror v).motion z) r := by
  rw [point,map_smul,reflectLp_place,← reflect_val,hi,point]

theorem cluster_reflect (hm : Mode hs Δ m) (hi : ∀ v, reflect hμ v m = m)
    (v z : Point 2) (r s : ℝ) :
    reflectLp hμ v (cluster hμ hs m z r s) =
      cluster hμ hs m ((mirror v).motion z) r s := by
  let B := point hμ hs m z s
  have he (z : Point 2) (r : ℝ) := (reflectLp_ae hμ v (point hμ hs m z r)).symm
  apply Lp.ext
  refine ((reflectLp_ae hμ v _).trans
    (((mirror v).preserving hμ).quasiMeasurePreserving.ae_eq_comp
      (packet_ae (point_bounded hμ hs hm 0 r) B))).trans ?_
  refine Filter.EventuallyEq.trans ?_ (packet_ae (point_bounded hμ hs hm 0 r)
    (point hμ hs m ((mirror v).motion z) s)).symm
  filter_upwards [he 0 r,he z s] with ω h₁ h₂
  rw [point_reflect hμ hs hi,mirror_zero] at h₁
  rw [point_reflect hμ hs hi] at h₂
  exact congrArg₂ (· * ·) h₁ h₂

theorem pair_reflect (hm : Mode hs Δ m) (hi : ∀ v, reflect hμ v m = m)
    (v z : Point 2) :
    reflect hμ v (pair hμ hs m z) = pair hμ hs m ((mirror v).motion z) := by
  rw [pair,pair,shell_reflect,cluster_reflect hμ hs hm hi,mirror_radius]

theorem place_point (c z : Point 2) (hr : 0 < r) (hs' : 0 < s) (m : Space μ) :
    place hμ hs c r (point hμ hs m z s) = r^Δ • point hμ hs m (c+r • z) (r*s) := by
  rw [point,point,map_smul,place_comp hμ hs hr hs',smul_smul,
    Real.mul_rpow hr.le hs'.le,mul_inv,mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr Δ).ne']

theorem place_packet_ae (c : Point 2) (r : ℝ) (hA : Bounded A) (B : Ambient μ) :
    place hμ hs c r (packet (μ := μ) A B) =ᵐ[μ.toMeasure]
      fun ω => place hμ hs c r A ω * place hμ hs c r B ω := by
  have he (F : Ambient μ) := (shift_ae hμ c (move hs (-log r) F)).trans
    ((shift_preserving hμ c).quasiMeasurePreserving.ae_eq_comp (move_ae hs (-log r) F))
  have hp := (sample_preserving hs (-log r)).comp (shift_preserving hμ c)
  refine ((he _).trans (hp.quasiMeasurePreserving.ae_eq_comp (packet_ae hA B))).trans ?_
  filter_upwards [he A,he B] with ω ha hb
  exact congrArg₂ (· * ·) ha.symm hb.symm

theorem place_cluster (hm : Mode hs Δ m) (c z : Point 2) (hr : 0 < r) (hs' : 0 < s) :
    place hμ hs c r (cluster hμ hs m z s s) =
      r^(2*Δ) • packet (μ := μ) (point hμ hs m c (r*s))
        (point hμ hs m (c+r • z) (r*s)) := by
  let X := point hμ hs m c (r*s)
  let Y := point hμ hs m (c+r • z) (r*s)
  apply Lp.ext
  refine (place_packet_ae hμ hs c r (point_bounded hμ hs hm 0 s)
    (point hμ hs m z s)).trans ?_
  filter_upwards [Lp.coeFn_smul (r^(2*Δ)) (packet (μ := μ) X Y),
    packet_ae (point_bounded hμ hs hm c (r*s)) Y,Lp.coeFn_smul (r^Δ) X,
    Lp.coeFn_smul (r^Δ) Y] with ω hp he hx hy
  rw [place_point hμ hs _ _ hr hs',place_point hμ hs _ _ hr hs',smul_zero,add_zero]
  change (r^Δ • X) ω * (r^Δ • Y) ω = (r^(2*Δ) • packet (μ := μ) X Y) ω
  rw [hx,hy,hp,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,he]
  simp only [smul_eq_mul,X,Y,show 2*Δ = Δ+Δ by ring,Real.rpow_add hr]
  ring

include hμ in
theorem compress (ht : 0 ≤ t) (hr : 0 < r) (hA : A ∈ localSpace μ (inside r)) :
    S hcf.1 t (shell hcf.1 r A) = shell hcf.1 r (move hcf.1 t A) := by
  have hi := move_inside hcf.1 hA (log r)
  rw [Real.exp_neg,Real.exp_log hr,inv_mul_cancel₀ hr.ne'] at hi
  rw [shell_apply,shell_apply,S_project hμ hcf ht hi,← move_add,← move_add,add_comm]

theorem pair_scale (hm : Mode hcf.1 Δ m) (hz : 0 < radius z) (hz' : radius z < 2)
    (ht : 0 ≤ t) :
    S hcf.1 t (pair hμ hcf.1 m z) =
      exp (-t*(2*Δ)) • pair hμ hcf.1 m (exp (-t) • z) := by
  have hs : 0 < radius z / 4 := by linarith
  have hi := cluster_inside hμ hcf.1 hm hz' hs hs (by linarith)
  have he := place_cluster hμ hcf.1 hm 0 z (Real.exp_pos (-t)) hs
  rw [place_apply,shiftLp_zero,Real.log_exp,neg_neg,zero_add,Real.rpow_def_of_pos
    (Real.exp_pos _),Real.log_exp] at he
  rw [pair,compress hμ hcf ht (by norm_num : (0:ℝ)<4) hi,he,map_smul,pair,
    radius_scale (Real.exp_pos _),mul_div_assoc]
  rfl

end StressTensor.Shear.Element
end
