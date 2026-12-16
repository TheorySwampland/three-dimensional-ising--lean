module

public import UniqueCFT.Observation.MaskReport
public import UniqueCFT.Observation.Signal

/-! Invariance of full-signal likelihoods under noise switching outside
the domain supporting the signal. Boundaries and supports are understood
in the spatial L² sense. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.StableMask

open MeasureTheory
open scoped RealInnerProductSpace

variable {X I J : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {V : Submodule ℝ (Lp ℝ 2 μ)} (h : StableMask V S)

/-- A spatial vector supported inside the visible set reads exactly
the same value before and after splicing in fresh noise. -/
theorem inner_select {v : V} (hv : ∀ᵐ x ∂μ, x ∉ S → v.val x = 0) (y w : V) :
    ⟪v, h.select y w⟫ = ⟪v, y⟫ := by
  change ⟪v.val, switchInput S y.val w.val⟫ = ⟪v.val, y.val⟫
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv, switchInput_apply h.measurable y.val w.val] with x hx he
  by_cases hs : x ∈ S
  · rw [he.1 hs]
  · rw [hx hs, inner_zero_left, inner_zero_left]

/-- Projecting a signal already supported in the mask leaves it unchanged. -/
theorem signal_eq_of_support (A : I → V) (ha : ∀ j, ∀ᵐ x ∂μ, x ∉ S → (A j).val x = 0) :
    h.signal A = A := by
  funext j
  apply Subtype.ext
  apply Lp.ext
  change switchInput S (A j).val (0 : Lp ℝ 2 μ) =ᵐ[μ] (A j).val
  filter_upwards [ha j, switchInput_apply h.measurable (A j).val (0 : Lp ℝ 2 μ),
    Lp.coeFn_zero ℝ 2 μ] with x hx he hz
  by_cases hs : x ∈ S
  · exact he.1 hs
  · rw [he.2 hs, hx hs]
    exact hz

variable [Fintype I]

theorem density_select (p : I → ℝ) (A : I → V)
    (ha : ∀ j, ∀ᵐ x ∂μ, x ∉ S → (A j).val x = 0) (y w : V) :
    Mixture.density p A (h.select y w) = Mixture.density p A y := by
  unfold Mixture.density Gaussian.kernel
  exact Finset.sum_congr rfl fun i _ => by rw [h.inner_select (ha i)]

/-- It suffices to check the spatial support one site at a time, even
for mixtures with a large configuration space. -/
theorem linear_density_select [Fintype J] (p : I → ℝ) (v : J → V)
    (σ : J → I → ℝ) (hv : ∀ j, ∀ᵐ x ∂μ, x ∉ S → (v j).val x = 0) (y w : V) :
    Mixture.density p (Signal.linear v σ) (h.select y w) =
      Mixture.density p (Signal.linear v σ) y := by
  have he (j : J) := h.inner_select (hv j) y w
  simp only [Mixture.density, Gaussian.kernel, Signal.inner_linear, he]

end UniqueCFT.Observation.StableMask
end
