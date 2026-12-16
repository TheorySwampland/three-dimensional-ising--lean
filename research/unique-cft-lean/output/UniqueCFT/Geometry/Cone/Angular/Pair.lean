module

public import UniqueCFT.Geometry.Cone.Angular.Oscillation
import UniqueCFT.Geometry.Cone.Height
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equality of the tilted and vertical angular means from a valuation.
This route uses neither a choice of a height measure nor an assumption
excluding atoms on the boundary of a curved profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Set Angular

private theorem measurable_vertical_shift {S : Set (ℝ → ℝ)} {H : (ℝ → ℝ) → ℝ}
    (h : ProfileValue S H) {g : ℝ → ℝ → ℝ} (hg : MonotoneOn g (Icc 0 1))
    (hm : MapsTo g (Icc 0 1) S) :
    Measurable (H ∘ Angular.shift g (fun _ => 0)) := by
  let clip := fun s : ℝ => min 1 (max 0 s)
  have hc (s : ℝ) : clip s ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hclip : Antitone (fun s => H (g (clip s))) := by
    intro x y hxy
    apply h.mono (hm (hc x)) (hm (hc y))
    exact hg (hc x) (hc y) (min_le_min le_rfl (max_le_max le_rfl hxy))
  have he : H ∘ Angular.shift g (fun _ => 0) = (fun s => H (g (clip s))) ∘ z := by
    funext θ
    have hz : clip (z θ) = z θ := by
      unfold clip
      rw [max_eq_right (z_mem θ).1,min_eq_right (z_mem θ).2]
    simp only [Function.comp_apply,hz]
    apply congrArg H
    funext y
    simp only [Angular.shift,sub_zero]
  rw [he]
  exact hclip.measurable.comp continuous_z.measurable

/-- Only the tilted reading needs an independent measurability proof. -/
theorem ProfilePair.equalMean {ε t : ℝ} {F L : ℝ → ℝ} (h : ProfilePair ε t F L)
    (ht : 0 < t) (hε : ε ∈ Ioc (0:ℝ) 1) (hf : Measurable F) :
    EqualMean F (fun θ => L (t / cut ε θ)) := by
  obtain ⟨S,H,hH,hF,hL⟩ := h
  let c := fun s : ℝ => ε + (1-ε)*s
  let g := fun s y : ℝ => c s / t * (1+y^2)
  have hc : Monotone c := fun x y hxy =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hε.2))
  have hg : MonotoneOn g (Icc 0 1) := by
    intro x _ y _ hxy u
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hc hxy) ht.le) (by positivity)
  have hr (s) (hs : s ∈ Icc (0:ℝ) 1) : t / c s ∈ Icc t (t / ε) := by
    have hp : ε ≤ c s := by simpa [c] using hc hs.1
    have hu : c s ≤ 1 := by simpa [c] using hc hs.2
    exact ⟨(le_div_iff₀ (hε.1.trans_le hp)).mpr (mul_le_of_le_one_right ht.le hu),
      div_le_div_of_nonneg_left ht.le hε.1 hp⟩
  have hv (s : ℝ) : g s = vertical (t / c s) := by
    funext y
    rw [vertical,div_div_eq_mul_div]
    unfold g
    ring
  have hm : MapsTo g (Icc 0 1) S := fun s hs => by rw [hv]; exact (hL _ (hr _ hs)).1
  have he (θ) : Angular.shift g phase θ = tilted ε t θ := by
    funext y
    exact (tilted_eq ht ε θ y).symm
  have he' (θ) : Angular.shift g (fun _ => 0) θ = g (z θ) := by
    funext y
    simp only [Angular.shift,sub_zero]
  have e₁ : H ∘ Angular.shift g phase = F :=
    funext fun θ => (congrArg H (he θ)).trans (hF θ).2
  have e₂ : H ∘ Angular.shift g (fun _ => 0) = fun θ => L (t / cut ε θ) := by
    funext θ
    rw [Function.comp_apply,he',hv]
    exact (hL _ (hr _ (z_mem θ))).2
  rw [← e₁,← e₂]
  exact shift_equal_mean hH hg hm (fun θ => by rw [he]; exact (hF θ).1)
    (fun θ => by rw [he']; exact hm (z_mem θ)) (by rwa [e₁])
    (measurable_vertical_shift hH hg hm)

end UniqueCFT.Geometry.Cone
end
