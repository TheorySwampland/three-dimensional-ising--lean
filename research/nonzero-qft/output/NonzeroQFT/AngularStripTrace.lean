module

public import NonzeroQFT.AngularGenericTrace
public import NonzeroQFT.AngularStripBound
public import NonzeroQFT.AngularStripGlue

/-! The last angular gluing step in the rotation audit, §8.3. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Function

/-- The correlation on this angular orbit extends near each real angle to a vertical
strip. Both its width and its growth constant may depend on the real center. -/
def LocalAngularStripEstimate (profile : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, ∃ (r C : ℝ) (F : ℂ → ℂ), 0 < r ∧ 0 ≤ C ∧
    DifferentiableOn ℂ F (angularVerticalStrip t r) ∧
    (∀ s : ℝ, |s - t| < r → F s = profile s) ∧
    (∀ z ∈ angularVerticalStrip t r, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|))

/-- The checked strip profiles of a periodic trace glue to one entire continuation
with one growth constant valid at all real parts. -/
theorem LocalAngularStripEstimate.entire {profile : ℝ → ℂ} {T : ℝ}
    (h : LocalAngularStripEstimate profile) (hT : 0 < T) (hp : Periodic profile T) :
    ∃ (G : ℂ → ℂ) (C : ℝ), 0 ≤ C ∧ Differentiable ℂ G ∧
      (∀ t : ℝ, G t = profile t) ∧
      (∀ z, ‖G z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|)) := by
  choose r c F hr hC hF htrace hbound using h
  obtain ⟨G, hG, agree, realTrace⟩ := exists_entire_of_vertical_strips profile r hr F hF htrace
  have hrealPeriod : Periodic (fun t : ℝ => G (t : ℂ)) T := by
    intro t
    change G ((t + T : ℝ) : ℂ) = G (t : ℂ)
    rw [realTrace, realTrace, hp]
  have hperiod := periodic_of_real_periodic (Complex.analyticOnNhd_univ_iff_differentiable.2 hG)
    hrealPeriod
  obtain ⟨C, hC', hglobal⟩ := exists_uniform_angular_bound_of_periodic hT hperiod (fun t =>
    ⟨r t, hr t, c t, hC t, fun z hz => (agree t hz).symm ▸ hbound t z hz⟩)
  exact ⟨G, C, hC', hG, realTrace, hglobal⟩

/-- The source strip estimate only has to be supplied around angles where the
points admit strict time ordering in one of the two coordinate directions. -/
def HasOrderedAngularStripEstimate (K : CorrelationKernel) : Prop :=
  ∀ n, 0 < n → Even n → ∀ (i j : Fin 3) (hij : i ≠ j) (x : Config 2 n),
    GenericProjectedConfig i j x → ∀ t : ℝ,
    (Injective (fun a => planeConfigRotation i j hij t x a i) ∨
      Injective (fun a => planeConfigRotation i j hij t x a j)) →
    ∃ (r C : ℝ) (F : ℂ → ℂ), 0 < r ∧ 0 ≤ C ∧
      DifferentiableOn ℂ F (angularVerticalStrip t r) ∧
      (∀ s : ℝ, |s-t| < r → F s = (K n (planeConfigRotation i j hij s x) : ℂ)) ∧
      (∀ z ∈ angularVerticalStrip t r, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|))

/-- Generic configurations are conull, and at every angle one of the two time
projections orders all insertions. The local strip estimates therefore imply the
entire profile estimate for almost every configuration. -/
theorem HasOrderedAngularStripEstimate.hasConullAngularGrowth {K : CorrelationKernel}
    (h : HasOrderedAngularStripEstimate K) : HasConullAngularGrowth K := by
  apply hasConullAngularGrowth_of_generic
  intro n hn he i j hij x hx
  let f (t : ℝ) : ℂ := K n (planeConfigRotation i j hij t x)
  have hlocal : LocalAngularStripEstimate f := fun t =>
    h n hn he i j hij x hx t (hx.injective_projection_or hij t)
  apply hlocal.entire (T := 2 * Real.pi) (by positivity)
  intro t
  change (K n (planeConfigRotation i j hij (t + 2 * Real.pi) x) : ℂ) = _
  simp only [f, planeConfigRotation, rotationConfigEquiv_apply, planeRotation,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Ordered-strip estimates may be verified on a convenient representative of the
separated correlation density. The sampled angular condition then holds for the
measurable version used in reconstruction. -/
theorem hasAEAngularGrowth_of_orderedStripRepresentative {K H : CorrelationKernel}
    (heq : ∀ n, 0 < n → Even n → H n =ᵐ[MeasureTheory.volume] K n)
    (h : HasOrderedAngularStripEstimate H) : HasAEAngularGrowth K :=
  hasAEAngularGrowth_of_conullRepresentative heq h.hasConullAngularGrowth

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
