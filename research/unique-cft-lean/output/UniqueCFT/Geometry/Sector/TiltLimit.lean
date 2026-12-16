module

public import UniqueCFT.Geometry.Sector.Tilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Approaching a cap by tilted cuts, and varying the angle at a fixed
positive cutoff. The comparison profiles are clipped at the original
vertical diamond so that a smaller reference domain is unnecessary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open Cone (tilted vertical cut)
open scoped Topology

variable {ε t θ φ d : ℝ} {p : Point}

theorem tilted_nonneg (ht : 0 < t) (he : 0 ≤ ε) (θ : ℝ) : 0 ≤ tilted ε t θ := by
  intro y
  change (0 : ℝ) ≤ tilted ε t θ y
  rw [tilted_split]
  positivity

theorem tilted_le_vertical (ht : 0 < t) (he : ε ≤ 1) (θ : ℝ) :
    tilted ε t θ ≤ vertical t :=
  (tilted_mono ht θ he).trans_eq (tilted_one t θ)

theorem tilted_exhaust (ht : 0 < t) (hp : p ∈ cone (tilted 0 t θ)) :
    ∃ ε : ℝ, 0 < ε ∧ p ∈ cone (tilted ε t θ) := by
  rw [tilted_zero ht θ] at hp
  let f := fun ε : ℝ => projection θ p + ε * light (Real.sin (θ/2)) (-Real.cos (θ/2)) p
  have h : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < t := by simpa only [f,zero_mul,add_zero] using hp.2.2
  obtain ⟨ε,he,hε⟩ := (eventually_mem_nhdsWithin.and
    (((h.tendsto 0).eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ f ε < t).exists
  exact ⟨ε,he,tilted_mem ht he.le hp.1 hp.2.1 hε⟩

private theorem depth_scale (r : ℝ) (p : Point) :
    depth 0 (r • p) = r * depth 0 p := by simp [depth]

private theorem height_scale {r : ℝ} (hr : 0 < r) (p : Point) :
    height 0 (r • p) = r * height 0 p := by
  simp only [height,depth_scale,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,mul_pow,
    div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem cone_scale {r : ℝ} (hr : 0 < r) (F : Profile) :
    (fun p : Point => r • p) ⁻¹' cone F ⊆ cone (r • F) := by
  refine interior_maximal ?_ ((isOpen_cone F).preimage (by fun_prop))
  intro p hp
  have hd := cone_depth hp
  have hh := cone_height hp
  rw [depth_scale] at hd
  rw [height_scale hr] at hh
  refine ⟨pos_of_mul_pos_right hd hr.le,pos_of_mul_pos_right hh hr.le,fun y => ?_⟩
  refine (mul_le_mul_of_nonneg_left (cone_le hp y) hr.le).trans_eq ?_
  simp only [price,depth_scale,height_scale hr,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,
    div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem cone_scale_exhaust {F : Profile} (hp : p ∈ cone F) :
    ∃ d : ℝ, 0 < d ∧ p ∈ cone ((1+d) • F) := by
  have h : Continuous (fun d : ℝ => (1+d) • p) := by fun_prop
  have h₀ : (1+(0:ℝ)) • p ∈ cone F := by simpa using hp
  obtain ⟨d,hd,h'⟩ := (eventually_mem_nhdsWithin.and
    (((h.tendsto 0).eventually ((isOpen_cone F).eventually_mem h₀)).filter_mono
      nhdsWithin_le_nhds) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ (1+d) • p ∈ cone F).exists
  exact ⟨d,hd,cone_scale (add_pos one_pos hd) F h'⟩

private theorem cut_close (he : ε ∈ Ioc (0 : ℝ) 1) (hd : 0 < d)
    (h : |φ-θ| ≤ d*ε) (z : ℝ) : cut ε (φ-z) ≤ (1+d) * cut ε (θ-z) := by
  have hc := Real.abs_cos_sub_cos_le (φ-z) (θ-z)
  rw [sub_sub_sub_cancel_right] at hc
  have h₁ := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hc.trans h))
    (sub_nonneg.mpr he.2)
  have h₂ := mul_le_mul_of_nonneg_right (sub_le_self 1 he.1.le) (mul_nonneg hd.le he.1.le)
  have h₃ := mul_le_mul_of_nonneg_left (Cone.cut_mem he.2 (θ-z)).1 hd.le
  unfold Cone.cut Cone.z at h₃ ⊢
  linarith only [h₁,h₂,h₃,mul_nonneg hd.le he.1.le]

theorem tilted_close (ht : 0 < t) (he : ε ∈ Ioc (0 : ℝ) 1) (hd : 0 < d)
    (h : |φ-θ| ≤ d*ε) :
    tilted ε t φ ≤ (1+d) • tilted ε t θ := by
  intro y
  rw [Pi.smul_apply,smul_eq_mul,Cone.tilted_eq ht,Cone.tilted_eq ht,← mul_assoc,
    ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (cut_close he hd h _) ht.le) (by positivity)

end UniqueCFT.Geometry.Sector
end
