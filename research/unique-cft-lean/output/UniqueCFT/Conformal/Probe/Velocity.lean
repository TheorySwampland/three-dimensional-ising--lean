module

public import UniqueCFT.Conformal.Probe.Approximation
import Mathlib.Tactic.Linarith

/-! Replace the velocity at the window center by the velocity at each
shifted position. The resulting sum is the joint lattice derivative,
so the subsequent integral can use cancellations at a close pair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]

/-- The coordinate directions need not form a basis. -/
def vector (a : I → X) (v : I → ℝ) : X := ∑ i, v i • a i

/-- Joint lattice derivative along a position-dependent velocity. -/
def directional (h : ℝ) (a : I → X) (v : X → I → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ i, v x i * centered h (a i) f x

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {μ : Measure X} [IsAddHaarMeasure μ] (φ : ContDiffBump (0 : X))
    {f u : X → ℝ} {a x : X} {h C ε : ℝ}

private theorem component (hf : LocallyIntegrable f μ) (hu : Measurable u)
    (hC : 0 ≤ C) (hx : |u x| ≤ C)
    (hv : ∀ y ∈ ball x φ.rOut, |u x - u y| ≤ ε)
    (hb : ∀ y ∈ ball x φ.rOut, |centered h a f y| ≤ C)
    (hd : |fderiv ℝ (smooth μ φ f) x a -
      ∫ z, centered h a f (x - z) ∂shiftLaw μ φ| ≤ ε) :
    Integrable (fun z => u (x - z) * centered h a f (x - z)) (shiftLaw μ φ) ∧
    |u x * fderiv ℝ (smooth μ φ f) x a -
      ∫ z, u (x - z) * centered h a f (x - z) ∂shiftLaw μ φ| ≤ 2 * C * ε := by
  have hloc : ∀ᵐ z ∂shiftLaw μ φ, x - z ∈ ball x φ.rOut := by
    filter_upwards [shiftLaw_ae μ φ] with z hz
    simpa only [mem_ball, dist_eq_norm, sub_right_comm x z x,
      sub_self, zero_sub, norm_neg] using hz
  have hi := centered_shift_integrable φ hf h x a
  have hj : Integrable (fun z => u (x - z) * centered h a f (x - z)) (shiftLaw μ φ) := by
    apply hi.bdd_mul (c := C + ε)
      (hu.comp (measurable_const.sub measurable_id')).aestronglyMeasurable
    filter_upwards [hloc] with z hz
    rw [Real.norm_eq_abs]
    change |u (x - z)| ≤ C + ε
    calc
      _ ≤ |u x| + |u x - u (x - z)| := by
        simpa only [sub_sub_cancel] using abs_sub (u x) (u x - u (x - z))
      _ ≤ _ := add_le_add hx (hv _ hz)
  refine ⟨hj, ?_⟩
  have h₁ : |u x * fderiv ℝ (smooth μ φ f) x a -
      u x * ∫ z, centered h a f (x - z) ∂shiftLaw μ φ| ≤ C * ε := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hx hd (abs_nonneg _) hC
  have h₂ : |u x * (∫ z, centered h a f (x - z) ∂shiftLaw μ φ) -
      ∫ z, u (x - z) * centered h a f (x - z) ∂shiftLaw μ φ| ≤ ε * C := by
    rw [← integral_const_mul, ← integral_sub (hi.const_mul _) hj, ← Real.norm_eq_abs]
    have hi' := norm_integral_le_of_norm_le_const
      (μ := shiftLaw μ φ) (C := ε * C) (f := fun z =>
        u x * centered h a f (x - z) - u (x - z) * centered h a f (x - z))
    simpa only [probReal_univ, mul_one] using hi' (by
      filter_upwards [hloc] with z hz
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact mul_le_mul (hv _ hz) (hb _ hz) (abs_nonneg _)
        ((abs_nonneg _).trans (hv _ hz)))
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- For a fixed smooth window, choose the mesh threshold before the
kernel, the trajectory, or the exterior data. -/
theorem directional_uniform (μ : Measure X) [IsAddHaarMeasure μ] (hC : 0 ≤ C)
    (he : 0 < ε) (e : I → X) (he' : ∀ i, ‖e i‖ ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ d →
      ∀ (f : X → ℝ) (v : X → I → ℝ) (x : X),
      LocallyIntegrable f μ → (∀ i, Measurable fun y => v y i) →
      (∀ y ∈ closedBall x (2 * φ.rOut), |f y| ≤ C) →
      (∀ i, |v x i| ≤ C) →
      (∀ i, ∀ y ∈ ball x φ.rOut, |v x i - v y i| ≤ ε) →
      (∀ i, ∀ y ∈ ball x φ.rOut, |centered h (e i) f y| ≤ C) →
      |fderiv ℝ (smooth μ φ f) x (vector e (v x)) -
        ∫ z, directional h e v f (x - z) ∂shiftLaw μ φ| ≤
        Fintype.card I * (2 * C * ε) := by
  obtain ⟨d, hd, hu⟩ := smooth_centered_uniform μ φ hC he
  refine ⟨d, hd, ?_⟩
  intro h hh hh' g v y hg mv hbg hv hvc hb
  have hi (i : I) := component φ (u := fun w => v w i)
    hg (mv i) hC (hv i) (hvc i) (hb i) (hu h hh hh' g y (e i) hg (he' i) hbg)
  simp only [vector, directional, _root_.map_sum, map_smul, smul_eq_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => (hi i).1), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => (hi i).2)

end UniqueCFT.Probe
end
