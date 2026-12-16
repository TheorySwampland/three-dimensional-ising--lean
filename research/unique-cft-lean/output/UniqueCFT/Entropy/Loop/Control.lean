module

public import UniqueCFT.Entropy.Loop.Measured

/-! At every fixed mesh the actual entropy loop has all the angular
integrability properties required for deleting the endpoint shells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Geometry MeasureTheory Real Set Filter

variable {S : Finset Site → ℝ} {N R r M : ℝ}

theorem measureLoop_deficit_measurable (h : StripEntropy S M) (g : Gap (N * R + N * r) (N * r)) :
    Measurable (fun p : ℝ × ℝ => ((measureLoop h g).cap p.1).deficit p.2) := by
  have hf := measurable_angular S (N * R + N * r) (N * r)
  exact measurable_const.mul (measurable_const.sub hf)

theorem measureLoop_deficit_bound (h : StripEntropy S M) (g : Gap (N * R + N * r) (N * r))
    (θ φ : ℝ) :
    |((measureLoop h g).cap θ).deficit φ| ≤ |N ^ 2 * r| * (M + M) := by
  change |N ^ 2 * r * (rootMean S (N*r) - angular S (N*R+N*r) (N*r) θ φ)| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (rootMean_abs_le h.site _) (angular_bound h.site _ _ _ _))) (abs_nonneg _)

private theorem finite_interval {f : ℝ → ℝ} (hf : Measurable f)
    {C a b : ℝ} (hb : ∀ x, |f x| ≤ C) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

theorem measureLoop_controlled (h : StripEntropy S M) (g : Gap (N * R + N * r) (N * r))
    (hR : 0 < R) (hr : 0 < r) : (measureLoop h g).Controlled := by
  have hm := measureLoop_deficit_measurable h g
  have he := measureLoop_deficit_bound h g
  refine ⟨(add_pos hR hr).le, measureLoop_positive h g hr, ?_,
    fun _ hb => (measureLoop_admissible h g hb.1.le hb.2).middle, ?_⟩
  · intro β hb θ _
    have hx : β / 4 ≤ β / 2 := by linarith [hb.1]
    have ht : Measurable ((measureLoop h g).cap θ).deficit := by
      simpa only [Function.comp_def] using hm.comp (show Measurable (fun φ : ℝ => (θ, φ)) by fun_prop)
    exact ⟨finite_interval ht (he θ) hx,
      finite_interval (ht.comp (measurable_const.sub measurable_id))
        (fun φ => he θ (π - φ)) hx⟩
  · intro β hb
    have hx : β / 4 ≤ β / 2 := by linarith [hb.1]
    have ht : Measurable
        (fun p : ℝ × ℝ => ((measureLoop h g).cap p.1).deficit (π - p.2)) := by
      simpa only [Function.comp_def] using
        hm.comp (show Measurable (fun p : ℝ × ℝ => (p.1, π - p.2)) by fun_prop)
    exact (rectangle_integrable
      (f := fun θ φ => ((measureLoop h g).cap θ).deficit φ) hm he hx).add
        (rectangle_integrable (f := fun θ φ => ((measureLoop h g).cap θ).deficit (π - φ))
          ht (fun θ φ => he θ (π - φ)) hx)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
