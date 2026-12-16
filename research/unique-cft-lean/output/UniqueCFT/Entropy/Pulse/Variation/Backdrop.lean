module

public import UniqueCFT.Entropy.Pulse.Variation.Window
public import UniqueCFT.Geometry.Pulse.Short.AffinePadding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common horizontal padding for all approximations of one side.
The Lipschitz constant in the growth estimate belongs to the original
profile. The approximants may have steeper slopes on the marked span. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {l p q r : Path}

theorem backdrop_segment (s : Speed R h τ k) (l p r : Path) (f : Shape) (i : Bool)
    {y : ℝ} (hy : y ∈ Icc 0 (offset R h τ k p i)) :
    backdrop R h τ k l i (displaced s l p r f i) y = f i y := by
  rw [backdrop,displaced_segment s l p r f i hy,add_sub_cancel_right]

theorem backdrop_sub (s : Speed R h τ k) (l p r : Path) (f g : Shape) (i : Bool) (y : ℝ) :
    backdrop R h τ k l i (displaced s l p r f i) y -
    backdrop R h τ k l i (displaced s l p r g i) y = f i y - g i y := by
  simp only [backdrop,displaced,add_sub_cancel_right,sub_sub_sub_cancel_right,
    add_sub_add_left_eq_sub]

theorem backdrop_lip (R h τ k : ℝ) (l : Path) (i : Bool) {g : Profile}
    (hg : Layer.Lip g) : Layer.Lip (backdrop R h τ k l i g) := by
  have hl : Layer.Lip (fun y => g (y + offset R h τ k l i)) := by
    obtain ⟨C,hC⟩ := hg
    refine ⟨C,fun x y => ?_⟩
    simpa only [add_sub_add_right_eq_sub] using hC (x+offset R h τ k l i) (y+offset R h τ k l i)
  apply hl.sub
  refine ⟨|2*endBend h τ k l|,fun x y => ?_⟩
  cases i <;> simp only [orient_true,orient_false,neg_sub_neg,shear,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_sub_comm y x,le_refl]

theorem focus_slope {g : Profile} (hg : Layer.Lip g) (x c t : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ Slope (focus x c t g) L := by
  obtain ⟨C,hC⟩ := hg
  refine ⟨|t| * |C|,by positivity,fun a b => ?_⟩
  rw [focus,focus,← mul_sub,sub_sub_sub_cancel_right,abs_mul,mul_assoc,abs_sub_comm (g (b+x))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (hC _ _).trans ?_
  rw [add_sub_add_right_eq_sub]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

theorem skyline_padding (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) (i : Bool) (a b t : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ P : ℝ, 4 ≤ P ∧ ∀ (m : Index s p q), Inside j i a b t m →
      ∀ (x₀ c w : ℝ), x₀ ∈ Icc a b → t ≤ c → c ≤ j.val i x₀ → 0 < w → w ≤ 1 →
        (∀ x, |x-x₀| ≤ P*w → x ∈ Ioo 0 (offset R h τ k p i) ∧ m.val i x = c) →
        AffineRemote w (skyline s l p r m.val i x₀ c (w/γ)) := by
  let B := fun m : Index s p q => backdrop R h τ k l i (displaced s l p r m.val i)
  have hB (m : Index s p q) : Layer.Lip (B m) :=
    backdrop_lip R h τ k l i ((admissible he hw m).lip i)
  obtain ⟨K,hK⟩ := hB j
  have hj : Layer.Lip (j.val i) := j.property.elim (fun h => h.lip i) (fun h => h.lip i)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hj.continuous.continuousOn
  let A := |C| + |t|
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let M := |K| + 2*A
  obtain ⟨P,hP,hpad⟩ := affine_padding γ M hγ (by unfold M; positivity)
  refine ⟨P,hP,fun m hm x₀ c w _ _ _ h₁ h₂ hflat => ?_⟩
  have flat (y : ℝ) (hy : |y| ≤ P*w) : B m (y+x₀) = c := by
    have hu := hflat (y+x₀) (by rwa [add_sub_cancel_right])
    exact (backdrop_segment s l p r m.val i (Ioo_subset_Icc_self hu.1)).trans hu.2
  have h0 : B m x₀ = c := by
    have hP' : 0 ≤ P := by linarith only [hP]
    simpa only [zero_add] using flat 0 (by rw [abs_zero]; exact mul_nonneg hP' h₁.le)
  have dist (x : ℝ) : |B m x - B j x| ≤ A := by
    rw [show B m x-B j x = _ from backdrop_sub s l p r m.val j.val i x]
    by_cases hx : x ∈ Icc a b
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hm.le i x))]
      unfold A
      linarith only [(le_abs_self _).trans ((hC _ hx).trans (le_abs_self _)),
        hm.floor _ hx,neg_le_abs t]
    rw [hm.outside x hx,sub_self,abs_zero]
    exact hA
  refine hpad h₁ h₂ (focus_slope (hB m) x₀ c (w/γ)) ?_ ?_
  · intro y hy
    change w/γ * (B m (y+x₀)-c) = 0
    rw [flat y hy,sub_self,mul_zero]
  intro y
  change |w/γ * (B m (y+x₀)-c)| ≤ _
  rw [abs_mul,abs_of_pos (div_pos h₁ hγ)]
  apply mul_le_mul_of_nonneg_left _ (div_pos h₁ hγ).le
  have hs := hK (y+x₀) x₀
  rw [add_sub_cancel_right] at hs
  have hh := (dist x₀)
  rw [h0,abs_sub_comm] at hh
  refine (abs_sub_le _ (B j (y+x₀)) _).trans ((add_le_add (dist _)
    ((abs_sub_le _ (B j x₀) _).trans (add_le_add hs hh))).trans ?_)
  unfold M
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg y),
    abs_nonneg K,mul_nonneg hA (abs_nonneg y)]

end UniqueCFT.Entropy.Pulse.Variation
end
