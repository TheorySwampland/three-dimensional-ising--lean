module

public import UniqueCFT.Analysis.Modular.Periodic.StripExtension
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith

/-! Two bounded holomorphic strips whose boundary values agree in
alternation give a bounded entire periodic function. Liouville's
theorem makes both closed strips constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex Function
open scoped Real

variable {a : ℝ} {F G : ℂ → ℂ}

theorem Strip.differentiable (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < a})
    (hG : DifferentiableOn ℂ G {z | 0 < z.im ∧ z.im < a})
    (hcF : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a})
    (hcG : ContinuousOn G {z | 0 ≤ z.im ∧ z.im ≤ a})
    (hf : ∀ t : ℝ, F (t + a * I) = G t)
    (hg : ∀ t : ℝ, G (t + a * I) = F t) :
    Differentiable ℂ (Strip.extend a F G) := by
  let H := Strip.extend a F G
  let q := (a : ℂ) * I
  have hq : q.im = a := by simp [q]
  have hp : Periodic H (q + q) := Strip.periodic ha _ _
  have hl : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → H z = F z := Strip.lower ha _ _
  have hu : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → H (z + q) = G z := Strip.upper ha hf hg
  have hd (z : ℂ) (h₀ : 0 ≤ z.im) (h₁ : z.im < a + a) : DifferentiableAt ℂ H z := by
    rcases h₀.lt_or_eq with hz | hz
    · exact differentiableAt_strip_pair hq hF hG hcF hcG hl hu hz h₁
    have hu' (w : ℂ) (hw : 0 ≤ w.im) (hw' : w.im ≤ a) : H (w + q + q) = F w := by
      rw [add_assoc, hp _, hl w hw hw']
    have hp' := differentiableAt_strip_pair (H := fun w => H (w + q))
      (z := z + q) hq hG hF hcG hcF hu hu'
      (by rw [add_im, hq]; linarith) (by rw [add_im, hq]; linarith)
    have he : DifferentiableAt ℂ (fun w => H (w + q + q)) z :=
      hp'.comp z (differentiableAt_id.add_const q)
    rwa [show (fun w => H (w + q + q)) = H from funext fun w =>
      (congrArg H (add_assoc _ _ _)).trans (hp w)] at he
  intro z
  let n := ⌊z.im / (a + a)⌋
  obtain ⟨h₀, h₁⟩ := Strip.reduce_mem ha z
  have he : DifferentiableAt ℂ (fun w => H (w - (n : ℂ) * (q + q))) z :=
    (hd (z - (n : ℂ) * (q + q)) h₀ h₁).comp z (differentiableAt_id.sub_const ((n : ℂ) * (q + q)))
  rwa [show (fun w => H (w - (n : ℂ) * (q + q))) = H from
    funext fun _ => hp.sub_int_mul_eq n] at he

/-- Both functions are equal throughout the closed strip, for an
arbitrary positive strip width. -/
theorem strip_constant (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < a})
    (hG : DifferentiableOn ℂ G {z | 0 < z.im ∧ z.im < a})
    (hcF : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a})
    (hcG : ContinuousOn G {z | 0 ≤ z.im ∧ z.im ≤ a})
    {C D : ℝ}
    (hbF : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → ‖F z‖ ≤ C)
    (hbG : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → ‖G z‖ ≤ D)
    (hf : ∀ t : ℝ, F (t + a * I) = G t)
    (hg : ∀ t : ℝ, G (t + a * I) = F t)
    (z : ℂ) (hl : 0 ≤ z.im) (hr : z.im ≤ a) : F z = F 0 ∧ G z = F 0 := by
  have hd := Strip.differentiable ha hF hG hcF hcG hf hg
  have h (w : ℂ) : Strip.extend a F G w = F 0 := by
    refine (hd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
      ⟨max C D, ?_⟩) w 0).trans (Strip.lower ha F G 0 le_rfl ha.le)
    rintro _ ⟨v, rfl⟩
    exact Strip.bounded ha hbF hbG v
  exact ⟨(Strip.lower ha F G z hl hr).symm.trans (h z),
    (Strip.upper ha hf hg z hl hr).symm.trans (h _)⟩

/-- Boundary formulation at the strip width used by the modular group. -/
theorem strip_periodic_constant
    (hF : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < π})
    (hG : DifferentiableOn ℂ G {z | 0 < z.im ∧ z.im < π})
    (hcF : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hcG : ContinuousOn G {z | 0 ≤ z.im ∧ z.im ≤ π})
    {C D : ℝ}
    (hbF : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → ‖F z‖ ≤ C)
    (hbG : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → ‖G z‖ ≤ D)
    (hf : ∀ t : ℝ, F (t + π * I) = G t)
    (hg : ∀ t : ℝ, G (t + π * I) = F t)
    (t : ℝ) : F t = F 0 ∧ G 0 = F 0 :=
  ⟨(strip_constant Real.pi_pos hF hG hcF hcG hbF hbG hf hg t le_rfl Real.pi_pos.le).1,
    (strip_constant Real.pi_pos hF hG hcF hcG hbF hbG hf hg 0 le_rfl Real.pi_pos.le).2⟩

end UniqueCFT.Modular
end
