module

public import UniqueCFT.Lattice.Report.Restart.Contractive
public import UniqueCFT.Lattice.Report.Restart.Dilation
public import UniqueCFT.Lattice.Report.Restart.AdmitSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare two adaptive updates by changing the gain first and
then the instrument at fixed relative gain. Both the mark and all
letter coordinates contract in mean square. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory QFTModel.Ising3D Response.Block Filter Set
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} {L r D : ℝ}

theorem delta_triangle {Y U Z : Allowed P s} {z : Site} {b : P.menu.A}
    (hu : (∫ σ, (delta Y U z b σ)^2 ∂ν.val.toMeasure) ≤ (D/4)^2)
    (hv : (∫ σ, (delta U Z z b σ)^2 ∂ν.val.toMeasure) ≤ 1/16*D^2) :
    (∫ σ, (delta Y Z z b σ)^2 ∂ν.val.toMeasure) ≤ (D/2)^2 := by
  have h := square_add_bound ((delta_local Y U z b).memLp_two ν.val)
    ((delta_local U Z z b).memLp_two ν.val) hu hv
  simp only [delta,sub_add_sub_cancel] at h
  exact h.trans_eq (by ring)

theorem Marker.contractive (M : Marker P) (ht : Tame P) (hr : r ≤ 1/2) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, P.Ready n r → Admissible P n r L →
      ∀ (i : P.menu.I) (g : Radial.Gain P) (good : ℕ → Prop),
      (∀ s, ∀ W : Allowed P s, P.applicable (s*n) i → good (s*n) →
        |g s W / W.referenceGain n - 1| ≤ r) →
      (∀ s, ∀ W V : Allowed P s, P.applicable (s*n) i → good (s*n) →
        ∀ D > (0:ℝ), Close W V D → LetterClose W V D →
          |g s W / W.referenceGain n - g s V / V.referenceGain n| ≤
            min (1/16) (1/(4*L))*D) → Contractive P n i g good := by
  filter_upwards [M.dilation_contract,ht.reference_square (by norm_num : (0:ℝ)<1/16)]
    with n hm hs H hA i g good hG hchange
  constructor
  intro s W V Y Z hn D hi hg hy hz hyi hzi h hl hd
  let α := g s W / W.referenceGain n
  let β := g s V / V.referenceGain n
  have ha : α ∈ Icc (1/2:ℝ) 2 := small_interval hr (hG s W hi hg)
  have hb : β ∈ Icc (1/2:ℝ) 2 := small_interval hr (hG s V hi hg)
  have hc : |α-β| ≤ min (1/16) (1/(4*L))*D := hchange s W V hi hg D hd h hl
  have he : W.Follows Y hn (α*W.referenceGain n) := by
    rwa [show α*W.referenceGain n = g s W from div_mul_cancel₀ _ (H.positive s W).ne']
  have he' : V.Follows Z hn (β*V.referenceGain n) := by
    rwa [show β*V.referenceGain n = g s V from div_mul_cancel₀ _ (H.positive s V).ne']
  refine ⟨hm he he' ha hb h hd (hc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le)),?_⟩
  have hu : W.error n i (β*W.referenceGain n) ≤ P.menu.slack := by
    refine H.accepts s W i hi _ ?_
    rw [mul_div_cancel_right₀ _ (H.positive s W).ne']
    exact hG s V hi hg
  have hf := W.advance_follows hn hi (H.fits i) hu
  have hβ : |β| ≤ 2 := by
    rw [abs_of_pos (show 0 < β by linarith only [hb.1])]
    exact hb.2
  have hx : L*|α-β| ≤ D/4 := by
    refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right
      (min_le_right _ _) hd.le)) hL.le).trans_eq ?_
    field_simp
  intro z b
  exact delta_triangle
    ((hA.slope he hf hyi ha hb z b).trans (pow_le_pow_left₀ (by positivity) hx 2))
    (hs hf he' hzi.symm hβ h hd z b)

end UniqueCFT.Report.Restart
end
