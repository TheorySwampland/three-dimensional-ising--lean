module

public import NonzeroQFT.Angular
public import NonzeroQFT.AngularAEOrbit

/-! Invariance of the almost-everywhere angular hypothesis under changes of density. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory

/-- The angular bound depends only on the Lebesgue almost-everywhere class of the density. -/
theorem HasAEAngularGrowth.congr {K H : CorrelationKernel} (hK : HasAEAngularGrowth K)
    (heq : ∀ n, 0 < n → Even n → K n =ᵐ[volume] H n) : HasAEAngularGrowth H := by
  intro n hn he i j hij θ
  let R (t : ℝ) := planeConfigRotation (n := n) i j hij t
  have hrot (t : ℝ) : ∀ᵐ x : Config 2 n ∂volume, K n (R t x) = H n (R t x) :=
    (measurePreserving_planeConfigRotation i j hij t).quasiMeasurePreserving.ae_eq_comp
      (heq n hn he)
  have hrat : ∀ᵐ x : Config 2 n ∂volume, ∀ q : ℚ,
      K n (R (q : ℝ) x) = H n (R (q : ℝ) x) ∧
      K n (R ((q : ℝ) + Real.pi / 2) x) = H n (R ((q : ℝ) + Real.pi / 2) x) :=
    ae_all_iff.2 fun q => (hrot (q : ℝ)).and (hrot ((q : ℝ) + Real.pi / 2))
  filter_upwards [hK n hn he i j hij θ, heq n hn he, hrot θ, hrat] with x hx hzero hθ hq
  obtain ⟨F, C, hC, hF, hFzero, hFθ, hFq, hb⟩ := hx
  refine ⟨F, C, hC, hF, hFzero.trans (congrArg Complex.ofReal hzero),
    hFθ.trans (congrArg Complex.ofReal hθ), fun q => ?_, hb⟩
  exact ⟨(hFq q).1.trans (congrArg Complex.ofReal (hq q).1),
    (hFq q).2.trans (congrArg Complex.ofReal (hq q).2)⟩

theorem hasAEAngularGrowth_congr {K H : CorrelationKernel}
    (heq : ∀ n, 0 < n → Even n → K n =ᵐ[volume] H n) :
    HasAEAngularGrowth K ↔ HasAEAngularGrowth H :=
  ⟨fun h => h.congr heq, fun h => h.congr fun n hn he => (heq n hn he).symm⟩

/-- For almost every configuration, one entire orbit agrees with the density at every real
angle and satisfies the angular growth bound (A50). -/
def HasConullAngularGrowth (K : CorrelationKernel) : Prop :=
  ∀ n, 0 < n → Even n → ∀ (i j : Fin 3) (hij : i ≠ j),
    ∀ᵐ x : Config 2 n ∂volume, ∃ (F : ℂ → ℂ) (C : ℝ), 0 ≤ C ∧ Differentiable ℂ F ∧
      (∀ θ : ℝ, F (θ : ℂ) = (K n (planeConfigRotation i j hij θ x) : ℂ)) ∧
      (∀ z, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|))

/-- An entire orbit agreeing at every real angle supplies the specified sample values. -/
theorem HasConullAngularGrowth.hasAEAngularGrowth {K : CorrelationKernel}
    (h : HasConullAngularGrowth K) : HasAEAngularGrowth K := by
  intro n hn he i j hij θ
  filter_upwards [h n hn he i j hij] with x hx
  obtain ⟨F, C, hC, hF, hreal, hb⟩ := hx
  refine ⟨F, C, hC, hF, ?_, hreal θ, fun q => ⟨hreal (q : ℝ), hreal ((q : ℝ) + Real.pi / 2)⟩, hb⟩
  simpa only [planeConfigRotation, planeRotation_zero hij, Complex.ofReal_zero,
    rotationConfigEquiv_apply, Matrix.one_mulVec] using hreal 0

/-- A density with a representative admitting entire orbits on a conull set satisfies the
almost-everywhere angular bound. -/
theorem hasAEAngularGrowth_of_conullRepresentative {K H : CorrelationKernel}
    (heq : ∀ n, 0 < n → Even n → H n =ᵐ[volume] K n) (hH : HasConullAngularGrowth H) :
    HasAEAngularGrowth K :=
  hH.hasAEAngularGrowth.congr heq

/-- Separate almost-everywhere invariance for each fixed angle gives constant entire
witnesses for the sampled orbit. -/
theorem hasAEAngularGrowth_of_ae_planeRotation_invariant {K : CorrelationKernel}
    (h : ∀ n, 0 < n → Even n → ∀ (i j : Fin 3) (hij : i ≠ j) (θ : ℝ),
      ∀ᵐ x : Config 2 n ∂volume, K n (planeConfigRotation i j hij θ x) = K n x) :
    HasAEAngularGrowth K := by
  intro n hn he i j hij θ
  let R (t : ℝ) := planeConfigRotation (n := n) i j hij t
  have hrat : ∀ᵐ x : Config 2 n ∂volume, ∀ q : ℚ,
      K n (R (q : ℝ) x) = K n x ∧ K n (R ((q : ℝ) + Real.pi / 2) x) = K n x :=
    ae_all_iff.2 fun q => (h n hn he i j hij (q : ℝ)).and (h n hn he i j hij ((q : ℝ) + Real.pi / 2))
  filter_upwards [h n hn he i j hij θ, hrat] with x hθ hq
  refine ⟨fun _ => (K n x : ℂ), ‖(K n x : ℂ)‖, norm_nonneg _, differentiable_const _, rfl,
    congrArg Complex.ofReal hθ.symm, fun q => ?_, fun z => ?_⟩
  · exact ⟨congrArg Complex.ofReal (hq q).1.symm, congrArg Complex.ofReal (hq q).2.symm⟩
  · calc
      ‖(K n x : ℂ)‖ = ‖(K n x : ℂ)‖ * 1 * 1 := by simp
      _ ≤ ‖(K n x : ℂ)‖ * (1 + |z.im|) * Real.exp (3 * |z.im|) := by
        gcongr
        · linarith [abs_nonneg z.im]
        · exact Real.one_le_exp (by positivity)

/-- The dense separated angular hypothesis implies the almost-everywhere version when the
density is continuous off the diagonals and already has the quarter-turn symmetry there. -/
theorem HasSeparatedAngularGrowth.hasAEAngularGrowth {K : CorrelationKernel}
    (h : HasSeparatedAngularGrowth K)
    (hcontinuous : ∀ n, 0 < n → Even n → ContinuousOn (K n) {x | Function.Injective x})
    (hquarter : ∀ n, 0 < n → Even n → ∀ (i j : Fin 3) (hij : i ≠ j)
      (x : Config 2 n), Function.Injective x →
        K n (planeConfigRotation i j hij (Real.pi / 2) x) = K n x) :
    HasAEAngularGrowth K := by
  apply hasAEAngularGrowth_of_ae_planeRotation_invariant
  intro n hn he i j hij θ
  filter_upwards [ae_injective_config n] with x hx
  exact h.density_planeRotation_invariant hn he i j hij (hcontinuous n hn he)
    (hquarter n hn he i j hij) θ x hx

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
