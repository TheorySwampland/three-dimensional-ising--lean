module

public import UniqueCFT.Lattice.Fusion.Leg.Walk
public import UniqueCFT.Lattice.Mirror.Mixing
import Mathlib.Tactic.Ring

/-! A mirror estimate for the difference of two normalized spin readings.
Only the outer reading needs a mass bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixing MeasureTheory IsingI.BoxHit

/-- Pairing a remote reading with a spin at the indicated site. -/
def spinResponse (ν : CriticalState) (H : SpinConfiguration → ℝ) (a : ℝ) (x : Site) : ℝ :=
  (∫ σ, spinValue σ x * H σ ∂ν.val.toMeasure) / a

private theorem site_local (x : Site) : SpinLocal {x} (fun σ => spinValue σ x) := by
  intro σ τ h
  simp only [spinValue,h x (by simp)]

private theorem step_abs (ν : CriticalState) (x y : Site) :
    (∫ σ, |spinValue σ x - spinValue σ y| ∂ν.val.toMeasure) ≤ 2 := by
  have h : SpinLocal {x,y} (fun σ => spinValue σ x - spinValue σ y) := by
    intro σ τ he
    simp only [spinValue,he x (by simp),he y (by simp)]
  have hu (σ : SpinConfiguration) : |spinValue σ x - spinValue σ y| ≤ 2 := by
    unfold spinValue
    split <;> split <;> norm_num
  simpa using integral_mono (h.abs.integrable ν.val) (integrable_const (2:ℝ)) hu

theorem response_mirror_step (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ {R : ℕ}, b ≤ R → ∀ {x y o : Site} {i : Fin 3}, MirrorStep x y o i →
        ∀ {T : Finset Site} {H : SpinConfiguration → ℝ}, SpinLocal T H →
          (∀ w ∈ T, R ≤ latticeRadius (w-o)) →
            ∀ {a : ℝ}, 0 < a → (∫ σ, |H σ| ∂ν.val.toMeasure) ≤ a →
              |spinResponse ν H a x - spinResponse ν H a y| ≤
                C * (1 / R) * Real.sqrt (density ν R / density ν 1) := by
  obtain ⟨b,C,hb,hC,h⟩ := exists_mirror_exterior ν false
  refine ⟨b,C*2,hb,by positivity,?_⟩
  intro R hr x y o i hs T H hH hT a ha hm
  let F := fun σ => spinValue σ x - spinValue σ y
  have hf : SpinLocal {x,y} F := by
    intro σ τ he
    simp only [F,spinValue,he x (by simp),he y (by simp)]
  have hl : ∀ z ∈ ({x,y} : Finset Site), latticeRadius (z-o) ≤ 1 := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hs.left
    · exact hs.right
  have ho (σ : SpinConfiguration) : F (σ ∘ siteReflection o i) = -F σ := by
    simp only [F,spinValue,Function.comp_apply,hs.reflect,hs.reverse,neg_sub]
  have hh := h o 1 R (by decide) (by simpa using hr) i _ _ hl hT F H hf hH ho (by simp)
  change |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤
    C * ((1:ℕ) / (R:ℝ)) * Real.sqrt (density ν R / density ν 1) *
      (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |H σ| ∂ν.val.toMeasure) at hh
  rw [Nat.cast_one] at hh
  have he : spinResponse ν H a x - spinResponse ν H a y =
      (∫ σ, F σ * H σ ∂ν.val.toMeasure) / a := by
    unfold spinResponse
    rw [← sub_div,← integral_sub (((site_local x).product hH).integrable ν.val)
      (((site_local y).product hH).integrable ν.val)]
    simp only [F,sub_mul]
  rw [he,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  apply hh.trans
  have ht : 0 ≤ C * (1/(R:ℝ)) * Real.sqrt (density ν R / density ν 1) := by positivity
  apply mul_le_mul _ hm (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left (step_abs ν x y) ht).trans_eq (by ring)

end UniqueCFT.Fusion
end
