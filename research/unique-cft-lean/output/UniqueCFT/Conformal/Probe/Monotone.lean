module

public import UniqueCFT.Conformal.Probe.Uniform
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Enlarge the common velocity and amplitude bound, or replace the
conditional law and posterior by eventually identical representatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe.KernelEstimates

open MeasureTheory Observation.Collision Filter

variable {X I ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  [MeasurableSpace X]
  {B Ω : ι → Type*} [∀ i, MeasurableSpace (B i)] [∀ i, Fintype (Ω i)]
  [∀ i, MeasurableSpace (Ω i)]
  {l : Filter ι} {ρ ρ' : ∀ i, Measure (B i)}
  {μ ν : Measure X} {U : Set X} {p p' : ∀ i, B i → Ω i → ℝ}
  {ξ : ∀ i, Ω i → X → ℝ} {g : X → ℝ → X} {v : ℝ → X → I → ℝ} {e : I → X}
  {h : ι → ℝ} {s : Regime} {H H' J C c K : ℝ}
  (hest : KernelEstimates l ρ p ξ μ ν U h e g v s H J C c K)

include hest

theorem mono (hH : 0 ≤ H) (hHH' : H ≤ H') :
    KernelEstimates l ρ p ξ μ ν U h e g v s H' J C c K := by
  refine { hest with interior := ?_ }
  intro n ε hε
  obtain ⟨G, L, r, A, hG, hu, hr, hA, hm, hi⟩ := hest.interior n ε hε
  refine ⟨G, L, r, A, hG, hu, hr, hA, hm, ?_⟩
  filter_upwards [hi] with i hfi
  refine ⟨hfi.1, hfi.2.1, fun t ht => ?_⟩
  have he := hfi.2.2 t ht
  refine ⟨he.1, he.2.trans ?_⟩
  simp only [derivativeCost, mul_pow]
  gcongr

theorem congr (hρ : ∀ᶠ i in l, ρ' i = ρ i) (hp : ∀ᶠ i in l, p' i = p i) :
    KernelEstimates l ρ' p' ξ μ ν U h e g v s H J C c K := by
  refine { hest with window := ?_, interior := ?_ }
  · filter_upwards [hest.window, hρ, hp] with i hi hρi hpi
    rwa [hρi, hpi]
  intro n ε hε
  obtain ⟨G, L, r, A, hG, hu, hr, hA, hm, hi⟩ := hest.interior n ε hε
  refine ⟨G, L, r, A, hG, hu, hr, hA, hm, ?_⟩
  filter_upwards [hi, hρ, hp] with i hfi hρi hpi
  rwa [hρi, hpi]

end UniqueCFT.Probe.KernelEstimates
end
