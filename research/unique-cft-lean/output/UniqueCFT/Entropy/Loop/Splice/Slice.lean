module

public import UniqueCFT.Entropy.Loop.Splice.Region
public import UniqueCFT.Entropy.Loop.Splice.Sweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Resolving the quadratic sweep speed costs one inverse aperture
after including the aperture factor in the normal reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Real MeasureTheory Geometry Filter Anchor Bend

variable {g : Bend} {r s ρ β N φ : ℝ} {S : Finset Site → ℝ} {M : ℝ}

theorem speed_bound (hg : g.Opening β) (hφ : φ ∈ Ioo 0 (β/2)) :
    β^2 ≤ 128*g.speed φ := by
  have hb : 0 ≤ β/4 := by linarith only [hg.positive]
  have he : β/4 ≤ 1 := by linarith only [hg.small]
  have hs : β/8 ≤ sin (β/4) := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb he 2) hb,sin_ge_sub_cube hb,hb]
  have hu := pow_le_pow_left₀ (div_nonneg hg.positive.le (by norm_num)) hs 2
  linarith only [hu,sq_nonneg (1-cos (β/4)),sin_sq_add_cos_sq (β/4),hg.speed_lower hφ]

theorem payload_nonneg (hd : g.Reserve ρ) (hs : Submodular S) (hm : SiteBound S M)
    (N β : ℝ) (hr : 0 < r) : 0 ≤ g.payload ρ S N β r :=
  integral_nonneg fun _ => mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg N) hr.le) (sub_nonneg.mpr (cos_le_one _)))
    (hd.nonneg hs hm _)

theorem integrable_cost (g : Bend) (hm : SiteBound S M) (N β r : ℝ) :
    IntegrableOn (fun φ => N^2*r*g.speed φ*g.cost ρ S (g.tip (N*r) φ)) (Ioo 0 (β/2)) := by
  have hc : Continuous (fun φ => N^2*r*g.speed φ) := by unfold speed; fun_prop
  apply (g.tip_cost hm (N*r) β).bdd_mul (c := |N^2*r| * 2)
    hc.measurable.aestronglyMeasurable
  refine .of_forall fun φ => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (show 0 ≤ g.speed φ from sub_nonneg.mpr (cos_le_one _))]
  exact mul_le_mul_of_nonneg_left
    (by unfold speed; linarith only [neg_one_le_cos (g.α-φ)]) (abs_nonneg _)

theorem charged (hg : g.Opening β) (hd : g.Reserve ρ)
    (hs : Submodular S) (hm : SiteBound S M) (N : ℝ) (hr : 0 < r) :
    N^2*r * (∫ φ in Ioo 0 (β/2), g.cost ρ S (g.tip (N*r) φ)) * β^2 ≤
      128*g.payload ρ S N β r := by
  rw [←integral_const_mul,←integral_mul_const,payload,←integral_const_mul]
  apply integral_mono_ae (((g.tip_cost hm _ _).const_mul (N^2*r)).mul_const _)
    ((integrable_cost g hm N β r).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  have hh := mul_le_mul_of_nonneg_right (speed_bound hg hφ)
    (mul_nonneg (mul_nonneg (sq_nonneg N) hr.le) (hd.nonneg hs hm (g.tip (N*r) φ)))
  linarith only [hh]

theorem pointwise (hg : g.Opening β) (hu : g.Reserve ρ)
    (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hd : ExteriorDecay S) (hn : 0 < N) (he : g.T = N*s)
    (h₁ : s ∈ Icc (1/2:ℝ) 6) (h₂ : r ∈ Ioo (s/4) (3*s/4)) :
    payment S N β (s,r) ≤ 384/β * g.payload ρ S N β r := by
  have hr : 0 < r := by linarith only [h₁.1,h₂.1]
  by_cases hz : (s,r) ∈ region
  · have ht : g.T = N*(s-r)+N*r := by rw [he]; ring
    have hb := hg.upper_loss hu hs hf hd hn hr hz.2.2 ht (scaled_interval hn he h₂)
    rw [payment,indicator_of_mem hz]
    dsimp only
    rw [loss_eq hs hf hd hn hr hz.2.2 ⟨hg.positive.le,Shoulder.Fillet.axis_angle_pi hg.range⟩]
    refine hb.trans ?_
    dsimp only
    rw [sub_add_cancel,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hg.positive]
    have hp := charged hg hu hs.submod hs.site N hr
    have hv : 0 ≤ N^2*r * (∫ φ in Ioo 0 (β/2), g.cost ρ S (g.tip (N*r) φ)) * β^2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hr.le)
        (integral_nonneg (fun _ => hu.nonneg hs.submod hs.site _))) (sq_nonneg _)
    linarith only [hp,mul_le_mul_of_nonneg_right h₁.2 hv]
  rw [payment,indicator_of_notMem hz]
  exact mul_nonneg (div_nonneg (by norm_num) hg.positive.le)
    (payload_nonneg hu hs.submod hs.site N β hr)

theorem slice_le (hg : g.Opening β) (hu : g.Reserve ρ)
    (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hd : ExteriorDecay S) (hn : 0 < N) (he : g.T = N*s)
    (h₁ : s ∈ Icc (1/2:ℝ) 6) :
    slice S N β s ≤
      384/β * exchange S g.active (g.filled ρ) (g.flip (g.filled ρ)) := by
  obtain ⟨hi,hv⟩ := hg.payload_integral hu hn he hs.submod hs.translate hs.site hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (div_nonneg (by norm_num) hg.positive.le))
  rw [slice_eq,←integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => payment_nonneg _ _ hg.positive.le _)
    (hi.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr =>
      pointwise hg hu hs hf hd hn he h₁ hr)

end UniqueCFT.Entropy.Sweep.Splice
end
