module

public import UniqueCFT.Conformal.Modular.Inclusion.AxisBase
public import UniqueCFT.Conformal.Modular.Inclusion.AxisUnique

/-!
# Uniqueness at the opposite edge of the strip

The lower real boundary determines the interior through a logarithmic
coordinate. Continuity then gives the upper edge. No growth bound on
the holomorphic vector is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

open Complex Borchers Filter
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

omit [NormedSpace ℂ E] in
theorem coordinate_cont (hc : ContinuousOn F strip) {t : ℝ} (ht : t < 1) :
    ContinuousWithinAt (F ∘ coordinate) edge (t : ℂ) := by
  have h₁ : coordinate (t : ℂ) ∈ strip := by rw [coordinate_real ht]; exact base_point _
  have h₂ : ContinuousAt coordinate (t : ℂ) := (coordinate_diff (.inr ht)).continuousAt
  refine (hc _ h₁).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h₂.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
  have hlt : ∀ᶠ z in 𝓝 (t : ℂ), z.re < 1 :=
    continuous_re.continuousAt.eventually (gt_mem_nhds ht)
  filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with z hz h
  rcases (show 0 ≤ z.im from hz).eq_or_lt with he | hp
  · have he' : (z.re : ℂ) = z := Complex.ext rfl he
    rw [← he', coordinate_real h]
    exact base_point _
  · exact punctured_le (interior_le (coordinate_open hp))

theorem strip_unique_interior (hd : DifferentiableOn ℂ F interior) (hc : ContinuousOn F strip)
    (hd' : DifferentiableOn ℂ G interior) (hc' : ContinuousOn G strip)
    (h : ∀ t : ℝ, F t = G t) {z : ℂ} (hz : z ∈ interior) : F z = G z := by
  have hh : DifferentiableOn ℂ coordinate EOW.UpperHalfPlane :=
    fun _ hy => (coordinate_diff (.inl hy)).differentiableWithinAt
  have hi : Set.MapsTo coordinate EOW.UpperHalfPlane interior := fun _ hy => coordinate_open hy
  have hp : 0 < (1 - exp (-z)).im := by
    simp only [sub_im, one_im, exp_im, neg_re, neg_im, Real.sin_neg, mul_neg, zero_sub, neg_neg]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  have he : coordinate (1 - exp (-z)) = z := by
    rw [coordinate, sub_sub_cancel, log_exp, neg_neg]
    · rw [neg_im]
      exact neg_lt_neg hz.2
    · rw [neg_im]
      exact (neg_nonpos.mpr hz.1.le).trans Real.pi_pos.le
  have hu := unique_on_ray (b := 1) (hd.comp hh hi) (hd'.comp hh hi)
    (fun _ ht => coordinate_cont hc ht) (fun _ ht => coordinate_cont hc' ht)
    (fun t ht => by rw [Function.comp_apply, Function.comp_apply, coordinate_real ht, h]) hp
  rwa [Function.comp_apply, Function.comp_apply, he] at hu

theorem strip_unique_top (hd : DifferentiableOn ℂ F interior) (hc : ContinuousOn F strip)
    (hd' : DifferentiableOn ℂ G interior) (hc' : ContinuousOn G strip)
    (h : ∀ t : ℝ, F t = G t) (s : ℝ) : F (s + π * I) = G (s + π * I) := by
  let f (t : ℝ) : ℂ := s + t * I
  have hf : Continuous f := by unfold f; fun_prop
  have hi (t : ℝ) : (f t).im = t := by simp [f]
  have hm : Set.MapsTo f (Set.Icc 0 π) strip := by
    intro t ht
    change 0 ≤ (f t).im ∧ (f t).im ≤ π
    rwa [hi]
  have he : Set.EqOn (F ∘ f) (G ∘ f) (Set.Ioo 0 π) := by
    intro t ht
    exact strip_unique_interior hd hc hd' hc' h (show f t ∈ interior by
      change 0 < (f t).im ∧ (f t).im < π
      rwa [hi])
  exact he.of_subset_closure (hc.comp hf.continuousOn hm) (hc'.comp hf.continuousOn hm)
    Set.Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne]) (Set.right_mem_Icc.mpr Real.pi_pos.le)

theorem strip_top (hd : DifferentiableOn ℂ F interior) (hc : ContinuousOn F strip)
    (h : ∀ t : ℝ, F t = F 0) : F (π * I) = F 0 := by
  simpa only [ofReal_zero, zero_add] using
    strip_unique_top hd hc (differentiableOn_const (F 0)) continuousOn_const h 0

end UniqueCFT.Modular.Inclusion
end
