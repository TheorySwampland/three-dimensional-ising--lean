module

public import NonzeroQFT.AngularEndpoint

/-! Norm control on every vertical line of an ordered endpoint strip. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Complex Set
open scoped InnerProductSpace

/-- The imaginary-angle norm identity can be centered at any interior real angle. -/
theorem norm_endpoint_eq_norm_real_of_gram {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {V : ℂ → H} {r : ℝ}
    (hV : DifferentiableOn ℂ V (angularVerticalStrip 0 r))
    (hGram : ∀ α s : ℝ, |α| < r → |α - s| < r → |α + s| < r →
      ⟪V ((α - s : ℝ) : ℂ), V ((α + s : ℝ) : ℂ)⟫_ℂ = ⟪V α, V α⟫_ℂ)
    {z : ℂ} (hz : z ∈ angularVerticalStrip 0 r) : ‖V z‖ = ‖V z.re‖ := by
  let α := z.re
  have hα : |α| < r := by simpa [α] using hz
  let δ := r - |α|
  have hδ : 0 < δ := sub_pos.mpr hα
  have hnear (s : ℝ) (hs : |s| < δ) : |α + s| < r :=
    (abs_add_le α s).trans_lt (by dsimp [δ] at hs; linarith)
  let W (w : ℂ) := V ((α : ℂ) + w)
  have hW : DifferentiableOn ℂ W (angularVerticalStrip 0 δ) := by
    apply hV.comp ((differentiableOn_const (c := (α : ℂ))).add differentiableOn_id)
    intro w hw
    change (α : ℂ) + w ∈ angularVerticalStrip 0 r
    simpa only [mem_angularVerticalStrip, add_re, ofReal_re, sub_zero] using
      hnear w.re (by simpa using hw)
  have hWGram (s : ℝ) (hs : |s| < δ) :
      ⟪W (-(s : ℂ)), W s⟫_ℂ = ⟪W 0, W 0⟫_ℂ := by
    have hsub : |α - s| < r := by
      simpa only [sub_eq_add_neg] using hnear (-s) (by simpa only [abs_neg] using hs)
    simpa only [W, ← ofReal_neg, ← ofReal_add, ← sub_eq_add_neg, add_zero] using
      hGram α s hα hsub (hnear s hs)
  simpa only [W, α, re_add_im, add_zero] using
    norm_endpoint_imaginary_rotation hδ hW hWGram z.im

/-- A compact real subwindow of the strict strip gives a uniform endpoint bound
at every imaginary height. -/
theorem exists_endpoint_norm_le_closedWindow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {V : ℂ → H} {a r : ℝ} (har : a < r)
    (hV : DifferentiableOn ℂ V (angularVerticalStrip 0 r))
    (hline : ∀ z ∈ angularVerticalStrip 0 r, ‖V z‖ = ‖V z.re‖) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ a → ‖V z‖ ≤ C := by
  have hmaps : MapsTo (fun α : ℝ => (α : ℂ)) (Icc (-a) a) (angularVerticalStrip 0 r) := by
    intro α hα
    simpa using (abs_le.mpr hα).trans_lt har
  have hcont : ContinuousOn (fun α : ℝ => ‖V α‖) (Icc (-a) a) :=
    (hV.continuousOn.comp continuous_ofReal.continuousOn hmaps).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max 1 C, le_max_left _ _, fun z hz => ?_⟩
  rw [hline z (by simpa using hz.trans_lt har)]
  exact (hC (mem_image_of_mem _ (abs_le.mp hz))).trans (le_max_right _ _)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
