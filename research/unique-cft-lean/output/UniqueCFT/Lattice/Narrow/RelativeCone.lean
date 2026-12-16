module

public import UniqueCFT.Lattice.Narrow.Inward
public import UniqueCFT.Geometry.Kelvin.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! At a straight edge of the classical record an inward movement
may use the classical side of the cone. Homotheties about a point of
the edge preserve the classical half-plane on the local chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow

open Set Metric Geometry.Kelvin

structure RelativeCone (U W : Set ℂ) (q : ℂ) (l κ : ℝ) (e : ℂ) : Prop where
  radius : 0 < l
  width : 0 < κ
  unit : ‖e‖ = 1
  slide : ∀ p ∈ closure U ∩ ball q (4*l), ∀ a ∈ Ioo (0:ℝ) (2*l),
    ball (p+a • e) (κ*a) ⊆ closure (U ∪ W)

def StraightBoundary (W : Set ℂ) (q e : ℂ) (l : ℝ) : Prop :=
  ∀ z ∈ ball q (4*l), ∀ x ∈ Icc (0:ℝ) l, ∀ s ∈ Ioo (0:ℝ) 1,
    s • z - (s-1) • (q+x • e) ∈ closure W ↔ z ∈ closure W

variable {U W : Set ℂ} {q e n : ℂ} {l κ r k : ℝ}

theorem InwardCone.relative (h : InwardCone U q l κ e) (W : Set ℂ) :
    RelativeCone U W q l κ e :=
  ⟨h.radius,h.width,h.unit,fun p hp a ha =>
    (h.slide p hp a ha).trans (closure_mono subset_union_left)⟩

theorem RelativeCone.of_open (hl : 0 < l) (hk : 0 < κ) (he : ‖e‖ = 1)
    (hi : ∀ p ∈ U ∩ ball q (4*l), ∀ a ∈ Ioo (0:ℝ) (2*l),
      ball (p+a • e) (κ*a) ⊆ closure (U ∪ W)) : RelativeCone U W q l κ e := by
  refine ⟨hl,hk,he,?_⟩
  rintro p ⟨hp,hq⟩ a ha w hw
  let S := ball q (4*l) ∩ (fun z => z + a • e) ⁻¹' (ball w (κ*a))
  have ho : IsOpen S := isOpen_ball.inter (isOpen_ball.preimage (continuous_id.add continuous_const))
  have hm : p ∈ S := ⟨hq,mem_ball'.mpr (mem_ball.mp hw)⟩
  obtain ⟨z,hz,hu⟩ := (_root_.mem_closure_iff.mp hp) S ho hm
  exact hi z ⟨hu,hz.1⟩ _ ha (mem_ball'.mpr (mem_ball.mp hz.2))

theorem RelativeCone.shrink (h : RelativeCone U W q l κ e)
    (hr : r ∈ Ioc 0 l) (hk : k ∈ Ioc 0 κ) : RelativeCone U W q r k e := by
  refine ⟨hr.1,hk.1,h.unit,?_⟩
  intro p hp a ha
  exact (ball_subset_ball (mul_le_mul_of_nonneg_right hk.2 ha.1.le)).trans
    (h.slide p ⟨hp.1,ball_subset_ball (by linarith only [hr.2]) hp.2⟩ a
      ⟨ha.1,by linarith only [ha.2,hr.2]⟩)

theorem StraightBoundary.shrink (h : StraightBoundary W q e l) (hr : r ≤ l) :
    StraightBoundary W q e r := by
  intro z hz x hx
  exact h z (ball_subset_ball (by linarith) hz) x ⟨hx.1,hx.2.trans hr⟩

theorem StraightBoundary.of_halfspace (hl : 0 < l) (he : ‖e‖ = 1) (hn : dot n e = 0)
    (hw : ∀ z ∈ ball q (4*l), z ∈ closure W ↔ dot n (z-q) ≤ 0) :
    StraightBoundary W q e l := by
  intro z hz x hx s hs
  have hs' := sub_pos.mpr hs.2
  have hx' : q + x • e ∈ ball q (4*l) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_of_nonneg hx.1]
    linarith only [hl,hx.2]
  have hy : s • z - (s-1) • (q+x • e) ∈ ball q (4*l) := by
    rw [show s • z - (s-1) • (q+x • e) = s • z + (1-s) • (q+x • e) by module]
    exact convex_ball q _ hz hx' hs.1.le hs'.le (by ring)
  rw [hw _ hy,hw _ hz,
    show s • z - (s-1) • (q+x • e) - q = s • (z-q) + ((1-s)*x) • e by module,
    dot_add,dot_smul,dot_smul,hn,mul_zero,add_zero]
  simpa only [mul_zero] using
    (mul_le_mul_iff_right₀ hs.1 : s * dot n (z-q) ≤ s * 0 ↔ dot n (z-q) ≤ 0)

end UniqueCFT.Narrow
end
