module

public import UniqueCFT.Entropy.Roll.Parametric

/-! For a fixed mesh, every subset of one bounded observation box
uses a subset of the same finite set of sites at almost every placement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set MeasureTheory Metric Real
open Geometry (conditional planeReading planeReading_eq)

theorem reading_box (S : Finset Site → ℝ) (K : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, ∀ N ∈ Ioc (0:ℝ) K, ∀ U V, Window U → Window V →
      U ⊆ closedBall 0 B → V ⊆ closedBall 0 B →
      |Curve.reading S N (ball 0 1) U V| ≤ C := by
  obtain ⟨T,hT⟩ := uniform_box (isBounded_closedBall (x := (0:ℂ)) (r := K*B))
  obtain ⟨C,hC⟩ := (T.powerset.finite_toSet.image (fun t => ‖S t‖)).bddAbove
  have he : ∀ A : Set ℂ, Window A → A ⊆ closedBall 0 (K*B) → |planeReading S A| ≤ C := by
    intro A hw ha
    rw [planeReading_eq hw,average,← norm_eq_abs]
    have ht : ∀ᵐ ω ∂law, ‖S (sites ω A)‖ ≤ C := by
      filter_upwards [ae_mem_cell] with ω hω
      exact hC (mem_image_of_mem _ (Finset.mem_powerset.mpr
        ((sites_mono isBounded_closedBall ha ω).trans (hT ω hω))))
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const ht
  refine ⟨C+C+C+C,?_⟩
  intro N hN U V hu hv h₁ h₂
  have hl {A : Set ℂ} (ha : A ⊆ closedBall 0 B) : magnify N A ⊆ closedBall 0 (K*B) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall_zero_iff,norm_smul,norm_eq_abs,abs_of_pos hN.1]
    exact mul_le_mul hN.2 (mem_closedBall_zero_iff.mp (ha hz)) (norm_nonneg _) (hN.1.le.trans hN.2)
  have h₀ : ball (0:ℂ) 1 ⊆ closedBall 0 B := (ball_subset_ball hb).trans ball_subset_closedBall
  have hw := (window_ball (0:ℂ) 1).magnify hN.1
  have hu' := hu.magnify hN.1
  have hv' := hv.magnify hN.1
  have ha := he _ (hw.union hu') (union_subset (hl h₀) (hl h₁))
  have hc := he _ (hw.union hv') (union_subset (hl h₀) (hl h₂))
  have hd := he _ hw (hl h₀)
  have hf := he _ ((hw.union hu').union hv') (union_subset (union_subset (hl h₀) (hl h₁)) (hl h₂))
  unfold Curve.reading conditional
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ha hc)) hd)) hf)

end UniqueCFT.Entropy.Sweep.Roll
end
