module

public import UniqueCFT.Entropy.Roll.Path

/-! Increasing the angle of the history decreases its rooted pressure.
A rotation identifies the two roots and places the shorter history
inside the longer one. The lattice orientations change by Haar rotation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Metric Real Set MeasureTheory Filter

variable {S : Finset Site → ℝ} {M d r θ ψ φ : ℝ}

theorem integral_score (hm : SiteBound S M) (d r : ℝ) (z : ℂ) (b : Circle) :
    Integrable (fun a => score S d r false (b * a) z) orientation := by
  have h := (measurable_score S d r false).comp
    ((measurable_id'.const_mul b).prodMk (measurable_const (a := z)))
  apply Integrable.of_bound h.aestronglyMeasurable M
  filter_upwards with a
  rw [Real.norm_eq_abs]
  exact score_bound hm _ _ _ _ _

theorem angular_anti (g : Gap d r) (h : Submodular S) (hm : SiteBound S M)
    (hθ : θ ∈ Icc 0 (π/2)) (hψ : ψ ∈ Icc 0 (π/2)) (ho : θ ≤ ψ) (φ : ℝ) :
    angular S d r ψ φ ≤ angular S d r θ φ := by
  let b := Circle.exp (ψ-θ)
  let ρ := capRadius d r (π-φ)
  have ht : rotation b (tracePoint d r θ ρ) = tracePoint d r ψ ρ := by
    rw [tracePoint, tracePoint, turn, ← add_assoc, sub_add_cancel]
  rw [angular, angular, pressure, pressure, ← integral_mul_left_eq_self _ b]
  have hi := integral_score hm d r (tracePoint d r θ ρ) 1
  simp only [one_mul] at hi
  apply integral_mono (integral_score hm d r _ b) hi
  intro a
  apply h.increment_antitone _ (Finset.notMem_erase _ _)
  intro i hin
  rw [mem_observed, g.cap_clock hθ, g.past_iff hθ] at hin
  change i ∈ observed d r false (b * a) (tracePoint d r ψ (capRadius d r (π-φ)))
  rw [mem_observed, g.cap_clock hψ, g.past_iff hψ]
  have hx := (rotated d r 0 θ (ψ-θ) _).mp hin.2
  rw [map_add, ht, add_zero, sub_add_cancel] at hx
  have he : rotation (b * a) (embed i) = rotation b (rotation a (embed i)) := by
    simp only [rotation_apply, Circle.coe_mul, mul_assoc]
  rw [he]
  exact ⟨hin.1, mono (sub_nonneg.mpr ho) le_rfl hx⟩

end UniqueCFT.Entropy.Sweep.Roll
end
