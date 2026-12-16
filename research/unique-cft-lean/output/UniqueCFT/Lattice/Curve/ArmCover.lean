module

public import UniqueCFT.Entropy.Curve.Frame
public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Tactic.FunProp

/-! Rectifiable frontiers of the straight contacts after any rigid
change of physical coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Narrow Metric Set

variable {A B : Set ℂ} {r a b u : ℝ}

theorem cover_frame (θ : Circle) (d : ℂ) (ha : CurveCover (frontier A)) :
    CurveCover (frontier (frame θ d ⁻¹' A)) := by
  let f : ℂ → ℂ := fun z => (rotation θ).symm (z+d)
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    exact ((rotation θ).symm.isometry.dist_eq (x+d) (y+d)).trans (dist_add_right _ _ _)
  obtain ⟨γ,a,b,hab,hγ,hc⟩ := ha
  refine ⟨f ∘ γ,a,b,hab,hi.lipschitzWith.lipschitzOnWith.comp_boundedVariationOn
    (mapsTo_univ γ _) hγ,?_⟩
  intro z hz
  obtain ⟨x,hx,he⟩ := hc ((frame_isometry θ d).continuous.frontier_preimage_subset A hz)
  exact ⟨x,hx,by simp only [Function.comp_apply,he,f,frame,sub_add_cancel,
    LinearIsometryEquiv.symm_apply_apply]⟩

private theorem cover_join (ha : CurveCover (frontier A)) (hb : CurveCover (frontier B)) :
    CurveCover (frontier (A ∪ B)) :=
  (ha.union hb).mono ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))

theorem cover_strip (r a b : ℝ) : CurveCover (frontier (strip r a b)) := by
  obtain ⟨R,hR⟩ := (window_strip r a b).bounded.closure.exists_norm_le
  let horizontal (c x : ℝ) : ℂ := ⟨x,c⟩
  let vertical (c x : ℝ) : ℂ := ⟨c,x⟩
  have ha : -|R| ≤ |R| := neg_le_self (abs_nonneg R)
  have hh (c : ℝ) : CurveCover (horizontal c '' Icc (-|R|) |R|) := by
    apply CurveCover.smooth ha
    have he : horizontal c = fun x : ℝ => (x : ℂ) + Complex.mk 0 c := by
      funext x; apply Complex.ext <;> simp [horizontal]
    rw [he]
    exact Complex.ofRealCLM.contDiff.contDiffOn.add contDiffOn_const
  have hv (c : ℝ) : CurveCover (vertical c '' Icc (-|R|) |R|) := by
    apply CurveCover.smooth ha
    have he : vertical c = fun x : ℝ => (c : ℂ) + (x : ℂ)*Complex.I := by
      funext x; apply Complex.ext <;> simp [vertical]
    rw [he]
    exact contDiffOn_const.add (Complex.ofRealCLM.contDiff.contDiffOn.mul contDiffOn_const)
  apply (((hh r).union (hh (-r))).union ((hv a).union (hv b))).mono
  intro z hz
  have hn := (hR z hz.1).trans (le_abs_self R)
  have hx := abs_le.mp ((Complex.abs_re_le_norm z).trans hn)
  have hy := abs_le.mp ((Complex.abs_im_le_norm z).trans hn)
  have hs : strip r a b = {z : ℂ | |z.im| < r} ∩ ({z | a < z.re} ∩ {z | z.re < b}) := rfl
  rw [hs] at hz
  rcases frontier_inter_subset _ _ hz with h|h
  · have he := frontier_lt_subset_eq Complex.continuous_im.abs (continuous_const (y := r)) h.1
    change |z.im| = r at he
    rcases le_total 0 z.im with h'|h'
    · rw [abs_of_nonneg h'] at he
      exact .inl (.inl ⟨z.re,hx,by rw [← he]⟩)
    rw [abs_of_nonpos h'] at he
    exact .inl (.inr ⟨z.re,hx,by rw [← he,neg_neg]⟩)
  rcases frontier_inter_subset _ _ h.2 with h'|h'
  · have he := frontier_lt_subset_eq (continuous_const (y := a)) Complex.continuous_re h'.1
    change a = z.re at he
    exact .inr (.inl ⟨z.im,hy,by rw [he]⟩)
  have he := frontier_lt_subset_eq Complex.continuous_re (continuous_const (y := b)) h'.2
  change z.re = b at he
  exact .inr (.inr ⟨z.im,hy,by rw [← he]⟩)

theorem cover_tube (r : ℝ) (hab : a ≤ b) : CurveCover (frontier (tube r a b)) := by
  have he : tube r a b = strip r a b ∪ (ball (a:ℂ) r ∪ ball (b:ℂ) r) := by
    refine Subset.antisymm ?_ (union_subset (strip_subset_tube _ _ _) ?_)
    · intro z hz
      by_cases h : z ∈ strip r a b
      · exact .inl h
      exact .inr (tube_sdiff_strip_subset _ _ _ ⟨hz,h⟩)
    rw [← tube_singleton,← tube_singleton]
    exact union_subset (tube_mono le_rfl hab _) (tube_mono hab le_rfl _)
  rw [he]
  exact cover_join (cover_strip _ _ _) (cover_join
    ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere)
    ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere))

theorem cover_openWing (r : ℝ) (hab : a ≤ b) : CurveCover (frontier (openWing r a b)) := by
  have hc : CurveCover (frontier (closedBall (0:ℂ) r)ᶜ) := by
    rw [frontier_compl]
    exact (CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere
  exact ((cover_tube r hab).union hc).mono
    ((frontier_inter_subset (tube r a b) (closedBall 0 r)ᶜ).trans
      (union_subset_union inter_subset_left inter_subset_right))

theorem cover_left (θ : Circle) (d : ℂ) {r u : ℝ} (hu : 0 ≤ u) :
    CurveCover (frontier (frame θ d ⁻¹' leftArm r u)) :=
  cover_frame θ d (cover_openWing r (neg_nonpos.mpr hu))

theorem cover_right (θ : Circle) (d : ℂ) {r u : ℝ} (hu : 0 ≤ u) :
    CurveCover (frontier (frame θ d ⁻¹' rightArm r u)) :=
  cover_frame θ d (cover_openWing r hu)

end UniqueCFT.Entropy.Sweep.Curve
end
