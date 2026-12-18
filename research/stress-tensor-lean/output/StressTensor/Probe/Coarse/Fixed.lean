module

public import StressTensor.Probe.Coarse.Width
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass to a fixed relative width before taking that width to zero.
No joint limit of the mesh and the aspect ratio is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe.Coarse

open Filter
open scoped Topology

/-- A convergent experiment at each sufficiently small fixed aspect ratio.
Each experiment may pick its own odd widths and a single constant cutoff. -/
def Fixed (X : ℝ → ℕ → ℝ → ℝ) (ω : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ (t : ℝ → ℕ) (M : ℝ),
    (∀ᶠ R : ℝ in atTop, Odd (t R)) ∧ Tendsto (fun R => (t R : ℝ) / R) atTop (𝓝 h) ∧
    h^(-ω) < M ∧ h * M < 1/16 ∧ Tendsto (fun R => X R (t R) M) atTop (𝓝 (F h))

variable {X : ℝ → ℕ → ℝ → ℝ} {ω L h c M : ℝ}
    {F : ℝ → ℝ} {t : ℝ → ℕ} {q : ℝ → ℕ}

theorem fixed_bounds (hh : 0 < h) (hc : h < c)
    (ht : Tendsto (fun R => (t R : ℝ) / R) atTop (𝓝 h))
    (hM : h^(-ω) < M) (hf : h * M < 1/16) :
    ∀ᶠ R : ℝ in atTop, h/2 ≤ (t R : ℝ) / R ∧ (t R : ℝ) / R ≤ c ∧
      (R / t R)^ω ≤ M ∧ (t R : ℝ) * M ≤ R/16 := by
  have he : Tendsto (fun R => (R / t R)^ω) atTop (𝓝 (h^(-ω))) := by
    have hu := (ht.inv₀ hh.ne').rpow_const (p := ω) (Or.inl (inv_ne_zero hh.ne'))
    simpa only [inv_div, Real.inv_rpow hh.le, Real.rpow_neg hh.le] using hu
  filter_upwards [ht.eventually_const_lt (half_lt_self hh), ht.eventually_le_const hc,
    he.eventually_le_const hM, (ht.mul_const M).eventually_le_const hf, eventually_gt_atTop 0]
    with R h₁ h₂ h₃ h₄ hR
  refine ⟨h₁.le,h₂,h₃,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hR] at h₄
  rwa [one_div, inv_mul_eq_div] at h₄

theorem Fixed.coarse (hf : Fixed X ω F) (hl : Tendsto F (𝓝[>] 0) (𝓝 L)) :
    Affine.CoarseLimit X ω L := by
  intro ε hε c hc
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hu : ∀ᶠ h : ℝ in 𝓝[>] 0, h < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  obtain ⟨h,hh,hc',hhL,t,M,ho,ht,hM,hm,hx⟩ :=
    (hp.and (hu.and ((Metric.tendsto_nhds.mp hl _ (half_pos hε)).and hf))).exists
  refine ⟨h/2,half_pos hh,M,t,?_⟩
  filter_upwards [ho, fixed_bounds hh hc' ht hM hm, Metric.tendsto_nhds.mp hx _ (half_pos hε)]
    with R hr hb he
  refine ⟨hr,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,?_⟩
  rw [← Real.dist_eq]
  exact (dist_triangle _ (F h) _).trans ((add_le_add he.le hhL.le).trans_eq (add_halves ε))

/-- Any odd rounding with the right relative size works for the real cutoff. -/
theorem of_real {T : ℝ → ℝ → ℕ} (hω : ω < 1)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, (∀ᶠ R : ℝ in atTop, Odd (T h R)) ∧
      Tendsto (fun R => (T h R : ℝ) / R) atTop (𝓝 h) ∧
      Tendsto (fun R => X R (T h R) (2*h^(-ω))) atTop (𝓝 (F h))) :
    Fixed X ω F := by
  filter_upwards [self_mem_nhdsWithin, ht,
    (cutoff_small hω).eventually_lt_const (by norm_num : (0:ℝ)<1/16)] with h hh he hM
  exact ⟨T h,cutoff ω h,he.1,he.2.1,cutoff_gt ω hh,hM,he.2.2⟩

theorem of_box {T : ℝ → ℝ → ℕ} (hω : ω < 1)
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, (∀ᶠ R : ℝ in atTop, Odd (T h R)) ∧
      Tendsto (fun R => (T h R : ℝ) / R) atTop (𝓝 h) ∧
      Tendsto (fun R => X R (T h R) (boxCutoff ω h)) atTop (𝓝 (F h))) :
    Fixed X ω F := by
  filter_upwards [self_mem_nhdsWithin, ht,
    (boxCutoff_small hω).eventually_lt_const (by norm_num : (0:ℝ)<1/16)] with h hh he hM
  exact ⟨T h,boxCutoff ω h,he.1,he.2.1,boxCutoff_gt ω hh,hM,he.2.2⟩

theorem real_multiple (hω : ω < 1) (hq : ∀ᶠ h in 𝓝[>] (0 : ℝ), Odd (q h))
    (hx : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Tendsto (fun R => X R (width (q h) h R) (2*h^(-ω))) atTop (𝓝 (F h))) :
    Fixed X ω F := by
  refine of_real (T := fun h => width (q h) h) hω ?_
  filter_upwards [self_mem_nhdsWithin, hq, hx] with h hh ho hl
  exact ⟨Eventually.of_forall (width_odd ho h),width_ratio ho hh,hl⟩

theorem box_multiple (hω : ω < 1) (hq : ∀ᶠ h in 𝓝[>] (0 : ℝ), Odd (q h))
    (hx : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Tendsto (fun R => X R (width (q h) h R) (boxCutoff ω h)) atTop (𝓝 (F h))) :
    Fixed X ω F := by
  refine of_box (T := fun h => width (q h) h) hω ?_
  filter_upwards [self_mem_nhdsWithin, hq, hx] with h hh ho hl
  exact ⟨Eventually.of_forall (width_odd ho h),width_ratio ho hh,hl⟩

end StressTensor.Probe.Coarse
end
