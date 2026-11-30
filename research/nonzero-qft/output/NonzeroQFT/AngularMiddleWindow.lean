module

public import NonzeroQFT.AngularHeightGrowth

/-! One strip growth constant from fixed-height rectangles over a common real interval. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Set Complex NonzeroQFT
open scoped Topology

/-- Shrink the real interval once to fit a fixed-width rectangle below every target.
Its frequency and real-axis bound are independent of both the target height and cutoff. -/
theorem exists_angularMiddle_growth_window {r w t₀ q c M C : ℝ} {F : ℂ → ℂ}
    (hw : 0 < w) (hwr : w < r) (ht₀ : 0 < t₀) (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F (angularVerticalStrip 0 r))
    (hheight : ∀ (u s a b freq : ℝ), |u| + a ≤ w → |s| = 1 → 0 < a → 0 < b → 0 < freq →
      freq*a = Real.pi/2 → ∃ B ≥ (0 : ℝ), B ≤ C * (1 + (t₀ * Real.exp (-(b+1)))⁻¹ ^ 3) ∧
        ‖F ((u : ℂ) + ((s*b : ℝ) : ℂ)*I)‖ ≤
          (6*M^2*(angularCutoffRatio q c*B))*(1+20*(1+(freq*b-Real.log (1-Real.exp (-(2*freq))))))) :
    ∃ D ≥ (0 : ℝ), ∀ z ∈ angularVerticalStrip 0 (w/2),
      ‖F z‖ ≤ D * (1+|z.im|) * Real.exp (3*|z.im|) := by
  let a := w/2
  have ha : 0 < a := half_pos hw
  let freq := (Real.pi/2) / a
  have hf : 0 < freq := div_pos (half_pos Real.pi_pos) ha
  have hfa : freq*a = Real.pi/2 := div_mul_cancel₀ _ ha.ne'
  have hmaps : MapsTo (fun x : ℝ => (x : ℂ)) (Icc (-a) a) (angularVerticalStrip 0 r) := by
    intro x hx
    simpa using (abs_le.mpr hx).trans_lt ((half_lt_self hw).trans hwr)
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image
    ((hF.continuousOn.comp continuous_ofReal.continuousOn hmaps).norm)
  apply angularStrip_growth_of_signed_heights (q₀ := q) (c := c) (M := M) (K₀ := K) hC ht₀ hf
  · intro x hx
    apply hK
    exact ⟨x, abs_le.mp (by simpa only [sub_zero] using hx.le),rfl⟩
  · intro x b hx hb s hs
    have hx' : |x| < w/2 := by simpa only [sub_zero] using hx
    exact hheight x s a b freq (by dsimp [a]; linarith) hs ha hb hf hfa

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
