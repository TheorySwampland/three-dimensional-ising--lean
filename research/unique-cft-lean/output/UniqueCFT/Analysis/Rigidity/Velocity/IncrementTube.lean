module

public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementMotion
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTube
import Mathlib.Tactic.Linarith

/-! A velocity in the tube at zero is automatically small. To test
directional derivatives we pay for the derivative norm only on the
chosen finite sample, so no derivative bound enters the slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Increment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {S : Set E} {L m : ℝ}

theorem tube_tests (h : ∀ s : Finset E, (s : Set E) ⊆ S → 0 ∈ s →
    ∀ a > (0:ℝ), ∃ (V : E → E) (C : ℝ),
      (∀ x ∈ s, V x ∈ tube F C a x) ∧
      ∀ x ∈ s, ∀ y ∈ s, ‖V y-V x-L • (y-x)‖ ≤ (L-m)*‖y-x‖ + a) :
    FiniteTests F S L m := by
  intro s hs hz ε hε
  let K := ∑ x ∈ s, ‖fderiv ℝ F x‖
  have hk : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let a := ε / (K+1)
  have hp : 0 < K+1 := by linarith only [hk]
  have ha : 0 < a := div_pos hε hp
  have he : (K+1)*a = ε := mul_div_cancel₀ _ hp.ne'
  have hl : a ≤ ε := by
    calc
      a = 1*a := (one_mul _).symm
      _ ≤ (K+1)*a := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk) ha.le
      _ = ε := he
  obtain ⟨V,C,hV,hI⟩ := h s hs hz a ha
  refine ⟨V,?_,fun x hx y hy => (hI x hx y hy).trans (add_le_add le_rfl hl),?_⟩
  · obtain ⟨v,hv,hv'⟩ := hV 0 hz
    exact (body_error hv hv').1.trans (by simpa only [norm_zero,mul_zero,zero_add] using hl)
  intro x hx
  obtain ⟨v,hv,hv'⟩ := hV x hx
  have hd : ‖fderiv ℝ F x‖ ≤ K := Finset.single_le_sum (f := fun z => ‖fderiv ℝ F z‖)
    (fun _ _ => norm_nonneg _) hx
  have hda : ‖fderiv ℝ F x‖ * a ≤ ε :=
    (mul_le_mul_of_nonneg_right (hd.trans (le_add_of_nonneg_right zero_le_one)) ha.le).trans_eq he
  linarith only [(body_error hv hv').2.2,hda]

end UniqueCFT.Rigidity.Velocity.Increment
end
